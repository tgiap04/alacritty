//! The main event loop which performs I/O on the pseudoterminal.

use std::borrow::Cow;
use std::collections::VecDeque;
use std::fmt::{self, Display, Formatter};
use std::fs::File;
use std::io::{self, ErrorKind, Read, Write};
use std::num::NonZeroUsize;
use std::sync::Arc;
use std::sync::mpsc::{self, Receiver, Sender, TryRecvError};
use std::thread::JoinHandle;
use std::time::Instant;

use log::error;
use polling::{Event as PollingEvent, Events, PollMode};

use crate::event::{self, Event, EventListener, WindowSize};
use crate::sync::FairMutex;
use crate::term::Term;
use crate::{thread, tty};
use vte::ansi;

/// Max bytes to read from the PTY before forced terminal synchronization.
pub(crate) const READ_BUFFER_SIZE: usize = 0x10_0000;

/// Max bytes to read from the PTY while the terminal is locked.
const MAX_LOCKED_READ: usize = u16::MAX as usize;

/// Observer of the raw bytes read from the PTY, see [`EventLoop::set_output_tap`].
pub type OutputTap = Box<dyn FnMut(&[u8]) + Send>;

/// Rewrites the bytes read from the PTY before they are parsed, see
/// [`EventLoop::set_output_filter`].
pub trait OutputFilter<T>: Send {
    /// Append to `output` what the parser is to be handed in place of `bytes`.
    ///
    /// Called with every byte read, in order and exactly once, and never with the [`Term`]
    /// locked, so slow work belongs here.
    fn filter(&mut self, bytes: &[u8], output: &mut Vec<u8>);

    /// Called with the [`Term`] locked once the parser was handed everything
    /// [`Self::filter`] appended.
    ///
    /// `held_back` is how many of the last bytes the parser is holding back for a synchronized
    /// update. Returns whether the terminal changed though the parser was handed nothing, so
    /// that a redraw is still due.
    fn parsed(&mut self, terminal: &mut Term<T>, held_back: usize) -> bool;
}

/// Messages that may be sent to the `EventLoop`.
#[derive(Debug)]
pub enum Msg {
    /// Data that should be written to the PTY.
    Input(Cow<'static, [u8]>),

    /// Indicates that the `EventLoop` should shut down, as Alacritty is shutting down.
    Shutdown,

    /// Instruction to resize the PTY.
    Resize(WindowSize),
}

/// The main event loop.
///
/// Handles all the PTY I/O and runs the PTY parser which updates terminal
/// state.
pub struct EventLoop<T: tty::EventedPty, U: EventListener> {
    poll: Arc<polling::Poller>,
    pty: T,
    rx: PeekableReceiver<Msg>,
    tx: Sender<Msg>,
    terminal: Arc<FairMutex<Term<U>>>,
    event_proxy: U,
    drain_on_exit: bool,
    ref_test: bool,
    output_tap: Option<OutputTap>,
    output_filter: Option<Box<dyn OutputFilter<U>>>,
}

impl<T, U> EventLoop<T, U>
where
    T: tty::EventedPty + event::OnResize + Send + 'static,
    U: EventListener + Send + 'static,
{
    /// Create a new event loop.
    pub fn new(
        terminal: Arc<FairMutex<Term<U>>>,
        event_proxy: U,
        pty: T,
        drain_on_exit: bool,
        ref_test: bool,
    ) -> io::Result<EventLoop<T, U>> {
        let (tx, rx) = mpsc::channel();
        let poll = polling::Poller::new()?.into();
        Ok(EventLoop {
            poll,
            pty,
            tx,
            rx: PeekableReceiver::new(rx),
            terminal,
            event_proxy,
            drain_on_exit,
            ref_test,
            output_tap: None,
            output_filter: None,
        })
    }

    /// Observe every byte read from the PTY, in order and exactly once.
    ///
    /// The tap runs on the PTY reader thread while the [`Term`] lock is held and before the
    /// bytes are parsed, so state read under that same lock is consistent with the bytes seen
    /// so far. It must be fast and must not lock the terminal.
    pub fn set_output_tap(&mut self, tap: Option<OutputTap>) {
        self.output_tap = tap;
    }

    /// Rewrite the bytes read from the PTY before they are parsed.
    ///
    /// The tap and the ref test recording still see the bytes as they were read.
    pub fn set_output_filter(&mut self, filter: Option<Box<dyn OutputFilter<U>>>) {
        self.output_filter = filter;
    }

    pub fn channel(&self) -> EventLoopSender {
        EventLoopSender { sender: self.tx.clone(), poller: self.poll.clone() }
    }

    /// Drain the channel.
    ///
    /// Returns `false` when a shutdown message was received.
    fn drain_recv_channel(&mut self, state: &mut State) -> bool {
        while let Some(msg) = self.rx.recv() {
            match msg {
                Msg::Input(input) => state.write_list.push_back(input),
                Msg::Resize(window_size) => self.pty.on_resize(window_size),
                Msg::Shutdown => return false,
            }
        }

        true
    }

    #[inline]
    fn pty_read<X>(
        &mut self,
        state: &mut State,
        buf: &mut [u8],
        mut writer: Option<&mut X>,
    ) -> io::Result<()>
    where
        X: Write,
    {
        let mut unprocessed = 0;
        let mut processed = 0;

        // With an output filter: how much of the unprocessed bytes it was shown, what it made
        // of them, how many bytes the parser was handed, and whether it asked for a redraw.
        let mut shown = 0;
        let mut filtered = Vec::new();
        let mut parsed = 0;
        let mut filter_changed = false;

        // Reserve the next terminal lock for PTY reading.
        let mut terminal_lease = Some(self.terminal.lease());
        let mut terminal = None;

        loop {
            // Read from the PTY.
            match self.pty.reader().read(&mut buf[unprocessed..]) {
                // This is received on Windows/macOS when no more data is readable from the PTY.
                Ok(0) if unprocessed == 0 => break,
                Ok(got) => unprocessed += got,
                Err(err) => match err.kind() {
                    ErrorKind::Interrupted | ErrorKind::WouldBlock => {
                        // Go back to mio if we're caught up on parsing and the PTY would block.
                        if unprocessed == 0 {
                            break;
                        }
                    },
                    _ => return Err(err),
                },
            }

            // Show the filter what is new before the terminal is locked for it. The lease is
            // given up meanwhile: it keeps `lock` callers waiting as surely as the lock does,
            // and a filter may take as long as decoding a picture.
            if let Some(filter) = &mut self.output_filter {
                if shown < unprocessed {
                    terminal_lease = None;
                    filter.filter(&buf[shown..unprocessed], &mut filtered);
                    shown = unprocessed;
                }
            }
            if terminal_lease.is_none() {
                terminal_lease = Some(self.terminal.lease());
            }

            // Attempt to lock the terminal.
            let locked = match &mut terminal {
                Some(locked) => locked,
                None => terminal.insert(match self.terminal.try_lock_unfair() {
                    // Force block if we are at the buffer size limit.
                    None if unprocessed >= READ_BUFFER_SIZE => self.terminal.lock_unfair(),
                    None => continue,
                    Some(terminal) => terminal,
                }),
            };

            // Write a copy of the bytes to the ref test file.
            if let Some(writer) = &mut writer {
                writer.write_all(&buf[..unprocessed]).unwrap();
            }

            if let Some(tap) = &mut self.output_tap {
                tap(&buf[..unprocessed]);
            }

            // Parse the incoming bytes.
            match &mut self.output_filter {
                Some(filter) => {
                    state.parser.advance(&mut **locked, &filtered);
                    parsed += filtered.len();
                    filtered.clear();
                    shown = 0;
                    filter_changed |= filter.parsed(&mut **locked, state.parser.sync_bytes_count());
                },
                None => {
                    state.parser.advance(&mut **locked, &buf[..unprocessed]);
                    parsed += unprocessed;
                },
            }

            // The parser is invisible to `Term`, so publish its sync state before the lock is
            // released.
            locked.set_sync_pending(state.in_synchronized_update());

            processed += unprocessed;
            unprocessed = 0;

            // Assure we're not blocking the terminal too long unnecessarily.
            if processed >= MAX_LOCKED_READ {
                break;
            }

            // The filter is never shown bytes with the terminal locked.
            if self.output_filter.is_some() {
                terminal = None;
            }
        }

        // Queue terminal redraw unless all parsed bytes were synchronized.
        if (state.parser.sync_bytes_count() < parsed && parsed > 0) || filter_changed {
            self.event_proxy.send_event(Event::Wakeup);
        }

        Ok(())
    }

    /// Apply the bytes held back by a synchronized update whose timeout was reached.
    fn expire_synchronized_update(&mut self, state: &mut State) {
        let mut terminal = self.terminal.lock();
        state.parser.stop_sync(&mut *terminal);
        // The caller queues a redraw whatever the filter answers.
        if let Some(filter) = &mut self.output_filter {
            filter.parsed(&mut *terminal, state.parser.sync_bytes_count());
        }
        terminal.set_sync_pending(state.in_synchronized_update());
    }

    #[inline]
    fn pty_write(&mut self, state: &mut State) -> io::Result<()> {
        state.ensure_next();

        'write_many: while let Some(mut current) = state.take_current() {
            'write_one: loop {
                match self.pty.writer().write(current.remaining_bytes()) {
                    Ok(0) => {
                        state.set_current(Some(current));
                        break 'write_many;
                    },
                    Ok(n) => {
                        current.advance(n);
                        if current.finished() {
                            state.goto_next();
                            break 'write_one;
                        }
                    },
                    Err(err) => {
                        state.set_current(Some(current));
                        match err.kind() {
                            ErrorKind::Interrupted | ErrorKind::WouldBlock => break 'write_many,
                            _ => return Err(err),
                        }
                    },
                }
            }
        }

        Ok(())
    }

    pub fn spawn(mut self) -> JoinHandle<(Self, State)> {
        thread::spawn_named("PTY reader", move || {
            let mut state = State::default();
            let mut buf = [0u8; READ_BUFFER_SIZE];

            let poll_opts = PollMode::Level;
            let mut interest = PollingEvent::readable(0);

            // Register TTY through EventedRW interface.
            if let Err(err) = unsafe { self.pty.register(&self.poll, interest, poll_opts) } {
                error!("Event loop registration error: {err}");
                return (self, state);
            }

            let mut events = Events::with_capacity(NonZeroUsize::new(1024).unwrap());

            let mut pipe = if self.ref_test {
                Some(File::create("./alacritty.recording").expect("create alacritty recording"))
            } else {
                None
            };

            'event_loop: loop {
                // Wakeup the event loop when a synchronized update timeout was reached.
                let handler = state.parser.sync_timeout();
                let timeout =
                    handler.sync_timeout().map(|st| st.saturating_duration_since(Instant::now()));

                events.clear();
                if let Err(err) = self.poll.wait(&mut events, timeout) {
                    match err.kind() {
                        ErrorKind::Interrupted => continue,
                        _ => {
                            error!("Event loop polling error: {err}");
                            break 'event_loop;
                        },
                    }
                }

                // Handle synchronized update timeout.
                if events.is_empty() && self.rx.peek().is_none() {
                    self.expire_synchronized_update(&mut state);
                    self.event_proxy.send_event(Event::Wakeup);
                    continue;
                }

                // Handle channel events, if there are any.
                if !self.drain_recv_channel(&mut state) {
                    break;
                }

                for event in events.iter() {
                    match event.key {
                        tty::PTY_CHILD_EVENT_TOKEN => {
                            if let Some(tty::ChildEvent::Exited(code)) = self.pty.next_child_event()
                            {
                                if let Some(code) = code {
                                    self.event_proxy.send_event(Event::ChildExit(code));
                                }
                                if self.drain_on_exit {
                                    let _ = self.pty_read(&mut state, &mut buf, pipe.as_mut());
                                }
                                self.terminal.lock().exit();
                                self.event_proxy.send_event(Event::Wakeup);
                                break 'event_loop;
                            }
                        },

                        tty::PTY_READ_WRITE_TOKEN => {
                            if event.is_interrupt() {
                                // Don't try to do I/O on a dead PTY.
                                continue;
                            }

                            if event.readable {
                                if let Err(err) = self.pty_read(&mut state, &mut buf, pipe.as_mut())
                                {
                                    // On Linux, a `read` on the master side of a PTY can fail
                                    // with `EIO` if the client side hangs up.  In that case,
                                    // just loop back round for the inevitable `Exited` event.
                                    // This sucks, but checking the process is either racy or
                                    // blocking.
                                    #[cfg(target_os = "linux")]
                                    if err.raw_os_error() == Some(libc::EIO) {
                                        continue;
                                    }

                                    error!("Error reading from PTY in event loop: {err}");
                                    break 'event_loop;
                                }
                            }

                            if event.writable {
                                if let Err(err) = self.pty_write(&mut state) {
                                    error!("Error writing to PTY in event loop: {err}");
                                    break 'event_loop;
                                }
                            }
                        },
                        _ => (),
                    }
                }

                // Register write interest if necessary.
                let needs_write = state.needs_write();
                if needs_write != interest.writable {
                    interest.writable = needs_write;

                    // Re-register with new interest.
                    self.pty.reregister(&self.poll, interest, poll_opts).unwrap();
                }
            }

            // The evented instances are not dropped here so deregister them explicitly.
            let _ = self.pty.deregister(&self.poll);

            (self, state)
        })
    }
}

/// Helper type which tracks how much of a buffer has been written.
struct Writing {
    source: Cow<'static, [u8]>,
    written: usize,
}

pub struct Notifier(pub EventLoopSender);

impl event::Notify for Notifier {
    fn notify<B>(&self, bytes: B)
    where
        B: Into<Cow<'static, [u8]>>,
    {
        let bytes = bytes.into();
        // Terminal hangs if we send 0 bytes through.
        if bytes.is_empty() {
            return;
        }

        let _ = self.0.send(Msg::Input(bytes));
    }
}

impl event::OnResize for Notifier {
    fn on_resize(&mut self, window_size: WindowSize) {
        let _ = self.0.send(Msg::Resize(window_size));
    }
}

#[derive(Debug)]
pub enum EventLoopSendError {
    /// Error polling the event loop.
    Io(io::Error),

    /// Error sending a message to the event loop.
    Send(mpsc::SendError<Msg>),
}

impl Display for EventLoopSendError {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            EventLoopSendError::Io(err) => err.fmt(f),
            EventLoopSendError::Send(err) => err.fmt(f),
        }
    }
}

impl std::error::Error for EventLoopSendError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            EventLoopSendError::Io(err) => err.source(),
            EventLoopSendError::Send(err) => err.source(),
        }
    }
}

#[derive(Clone)]
pub struct EventLoopSender {
    sender: Sender<Msg>,
    poller: Arc<polling::Poller>,
}

impl EventLoopSender {
    pub fn send(&self, msg: Msg) -> Result<(), EventLoopSendError> {
        self.sender.send(msg).map_err(EventLoopSendError::Send)?;
        self.poller.notify().map_err(EventLoopSendError::Io)
    }
}

/// All of the mutable state needed to run the event loop.
///
/// Contains list of items to write, current write state, etc. Anything that
/// would otherwise be mutated on the `EventLoop` goes here.
#[derive(Default)]
pub struct State {
    write_list: VecDeque<Cow<'static, [u8]>>,
    writing: Option<Writing>,
    parser: ansi::Processor,
}

impl State {
    /// Whether the parser is inside a synchronized update.
    ///
    /// This is true from the moment the start sequence is parsed, before any byte has been held
    /// back.
    #[inline]
    fn in_synchronized_update(&self) -> bool {
        self.parser.sync_timeout().sync_timeout().is_some()
    }

    #[inline]
    fn ensure_next(&mut self) {
        if self.writing.is_none() {
            self.goto_next();
        }
    }

    #[inline]
    fn goto_next(&mut self) {
        self.writing = self.write_list.pop_front().map(Writing::new);
    }

    #[inline]
    fn take_current(&mut self) -> Option<Writing> {
        self.writing.take()
    }

    #[inline]
    fn needs_write(&self) -> bool {
        self.writing.is_some() || !self.write_list.is_empty()
    }

    #[inline]
    fn set_current(&mut self, new: Option<Writing>) {
        self.writing = new;
    }
}

impl Writing {
    #[inline]
    fn new(c: Cow<'static, [u8]>) -> Writing {
        Writing { source: c, written: 0 }
    }

    #[inline]
    fn advance(&mut self, n: usize) {
        self.written += n;
    }

    #[inline]
    fn remaining_bytes(&self) -> &[u8] {
        &self.source[self.written..]
    }

    #[inline]
    fn finished(&self) -> bool {
        self.written >= self.source.len()
    }
}

struct PeekableReceiver<T> {
    rx: Receiver<T>,
    peeked: Option<T>,
}

impl<T> PeekableReceiver<T> {
    fn new(rx: Receiver<T>) -> Self {
        Self { rx, peeked: None }
    }

    fn peek(&mut self) -> Option<&T> {
        if self.peeked.is_none() {
            self.peeked = self.rx.try_recv().ok();
        }

        self.peeked.as_ref()
    }

    fn recv(&mut self) -> Option<T> {
        if self.peeked.is_some() {
            self.peeked.take()
        } else {
            match self.rx.try_recv() {
                Err(TryRecvError::Disconnected) => panic!("event loop channel closed"),
                res => res.ok(),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    use std::sync::Mutex;

    use polling::Poller;

    use crate::event::VoidListener;
    use crate::term::Config;
    use crate::term::test::TermSize;

    /// PTY double whose reader yields scripted chunks, then reports end of data.
    struct FakePty {
        chunks: VecDeque<Vec<u8>>,
        sink: io::Sink,
        on_exhausted: Option<Box<dyn FnOnce() + Send>>,
    }

    impl io::Read for FakePty {
        fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
            let Some(chunk) = self.chunks.pop_front() else {
                if let Some(on_exhausted) = self.on_exhausted.take() {
                    on_exhausted();
                }
                return Ok(0);
            };
            buf[..chunk.len()].copy_from_slice(&chunk);
            Ok(chunk.len())
        }
    }

    impl tty::EventedReadWrite for FakePty {
        type Reader = FakePty;
        type Writer = io::Sink;

        unsafe fn register(
            &mut self,
            _: &Arc<Poller>,
            _: PollingEvent,
            _: PollMode,
        ) -> io::Result<()> {
            Ok(())
        }

        fn reregister(&mut self, _: &Arc<Poller>, _: PollingEvent, _: PollMode) -> io::Result<()> {
            Ok(())
        }

        fn deregister(&mut self, _: &Arc<Poller>) -> io::Result<()> {
            Ok(())
        }

        fn reader(&mut self) -> &mut Self::Reader {
            self
        }

        fn writer(&mut self) -> &mut Self::Writer {
            &mut self.sink
        }
    }

    impl tty::EventedPty for FakePty {
        fn next_child_event(&mut self) -> Option<tty::ChildEvent> {
            None
        }
    }

    impl event::OnResize for FakePty {
        fn on_resize(&mut self, _: WindowSize) {}
    }

    fn event_loop(
        chunks: &[&[u8]],
    ) -> (EventLoop<FakePty, VoidListener>, Arc<FairMutex<Term<VoidListener>>>) {
        event_loop_for(chunks, VoidListener, VoidListener)
    }

    fn event_loop_for<U: EventListener + Send + 'static>(
        chunks: &[&[u8]],
        term_listener: U,
        loop_listener: U,
    ) -> (EventLoop<FakePty, U>, Arc<FairMutex<Term<U>>>) {
        let terminal = Arc::new(FairMutex::new(Term::new(
            Config::default(),
            &TermSize::new(80, 24),
            term_listener,
        )));
        let pty = FakePty {
            chunks: chunks.iter().map(|chunk| chunk.to_vec()).collect(),
            sink: io::sink(),
            on_exhausted: None,
        };
        let event_loop = EventLoop::new(terminal.clone(), loop_listener, pty, false, false)
            .expect("create event loop");
        (event_loop, terminal)
    }

    #[test]
    fn output_tap_receives_exactly_the_bytes_read_under_the_term_lock() {
        let (mut event_loop, terminal) = event_loop(&[b"hello ", b"\x1b[31mworld\x1b[0m\r\n"]);

        let seen = Arc::new(Mutex::new(Vec::new()));
        let lock_was_held = Arc::new(Mutex::new(Vec::new()));
        event_loop.set_output_tap(Some(Box::new({
            let seen = seen.clone();
            let lock_was_held = lock_was_held.clone();
            let terminal = terminal.clone();
            move |bytes| {
                lock_was_held.lock().unwrap().push(terminal.try_lock_unfair().is_none());
                seen.lock().unwrap().extend_from_slice(bytes);
            }
        })));

        let mut state = State::default();
        let mut buf = [0u8; 4096];
        event_loop.pty_read::<io::Sink>(&mut state, &mut buf, None).expect("pty_read");

        assert_eq!(*seen.lock().unwrap(), b"hello \x1b[31mworld\x1b[0m\r\n");
        let lock_was_held = lock_was_held.lock().unwrap();
        assert!(!lock_was_held.is_empty());
        assert!(lock_was_held.iter().all(|held| *held));

        // The bytes were still parsed after being tapped.
        let term = terminal.lock();
        assert_eq!(term.grid()[crate::index::Line(0)][crate::index::Column(0)].c, 'h');
    }

    #[test]
    fn unset_output_tap_does_not_affect_parsing() {
        let (mut event_loop, terminal) = event_loop(&[b"abc"]);
        let mut state = State::default();
        let mut buf = [0u8; 4096];
        event_loop.pty_read::<io::Sink>(&mut state, &mut buf, None).expect("pty_read");

        let term = terminal.lock();
        assert_eq!(term.grid()[crate::index::Line(0)][crate::index::Column(2)].c, 'c');
    }

    #[test]
    fn output_tap_can_be_cleared() {
        let (mut event_loop, _terminal) = event_loop(&[b"abc"]);
        let calls = Arc::new(Mutex::new(0usize));
        event_loop.set_output_tap(Some(Box::new({
            let calls = calls.clone();
            move |_| *calls.lock().unwrap() += 1
        })));
        event_loop.set_output_tap(None);

        let mut state = State::default();
        let mut buf = [0u8; 4096];
        event_loop.pty_read::<io::Sink>(&mut state, &mut buf, None).expect("pty_read");
        assert_eq!(*calls.lock().unwrap(), 0);
    }

    fn read_pending_chunks(event_loop: &mut EventLoop<FakePty, VoidListener>, state: &mut State) {
        let mut buf = [0u8; 4096];
        event_loop.pty_read::<io::Sink>(state, &mut buf, None).expect("pty_read");
    }

    #[test]
    fn sync_update_start_with_text_marks_sync_pending() {
        let (mut event_loop, terminal) = event_loop(&[b"\x1b[?2026hhello"]);
        assert!(!terminal.lock().is_sync_pending());

        read_pending_chunks(&mut event_loop, &mut State::default());

        let term = terminal.lock();
        assert!(term.is_sync_pending());
        // The text is held back by the parser, so the grid has not seen it yet.
        assert_eq!(term.grid()[crate::index::Line(0)][crate::index::Column(0)].c, ' ');
    }

    #[test]
    fn sync_update_start_alone_marks_sync_pending() {
        let (mut event_loop, terminal) = event_loop(&[b"\x1b[?2026h"]);

        read_pending_chunks(&mut event_loop, &mut State::default());

        assert!(terminal.lock().is_sync_pending());
    }

    #[test]
    fn sync_update_end_clears_sync_pending_and_applies_the_held_bytes() {
        let (mut event_loop, terminal) = event_loop(&[b"\x1b[?2026hhello"]);
        let mut state = State::default();
        read_pending_chunks(&mut event_loop, &mut state);
        assert!(terminal.lock().is_sync_pending());

        event_loop.pty.chunks.push_back(b"\x1b[?2026l".to_vec());
        read_pending_chunks(&mut event_loop, &mut state);

        let term = terminal.lock();
        assert!(!term.is_sync_pending());
        assert_eq!(term.grid()[crate::index::Line(0)][crate::index::Column(0)].c, 'h');
    }

    #[test]
    fn back_to_back_sync_updates_stay_pending() {
        let (mut event_loop, terminal) = event_loop(&[b"\x1b[?2026hone\x1b[?2026l\x1b[?2026htwo"]);

        read_pending_chunks(&mut event_loop, &mut State::default());

        let term = terminal.lock();
        assert!(term.is_sync_pending());
        assert_eq!(term.grid()[crate::index::Line(0)][crate::index::Column(0)].c, 'o');
        assert_eq!(term.grid()[crate::index::Line(0)][crate::index::Column(3)].c, ' ');
    }

    #[test]
    fn sync_update_timeout_clears_sync_pending_and_applies_the_held_bytes() {
        let (mut event_loop, terminal) = event_loop(&[b"\x1b[?2026hhello"]);
        let mut state = State::default();
        read_pending_chunks(&mut event_loop, &mut state);
        assert!(terminal.lock().is_sync_pending());

        event_loop.expire_synchronized_update(&mut state);

        let term = terminal.lock();
        assert!(!term.is_sync_pending());
        assert_eq!(term.grid()[crate::index::Line(0)][crate::index::Column(0)].c, 'h');
    }

    #[test]
    fn sync_pending_stays_false_without_a_sync_update() {
        let (mut event_loop, terminal) = event_loop(&[b"plain output\r\n"]);

        read_pending_chunks(&mut event_loop, &mut State::default());

        assert!(!terminal.lock().is_sync_pending());
    }

    #[test]
    fn decstbm_changes_the_reported_scroll_region() {
        use crate::index::Line;

        let (mut event_loop, terminal) = event_loop(&[b"\x1b[5;10r"]);
        assert_eq!(*terminal.lock().scroll_region(), Line(0)..Line(24));

        let mut state = State::default();
        read_pending_chunks(&mut event_loop, &mut state);
        assert_eq!(*terminal.lock().scroll_region(), Line(4)..Line(10));

        event_loop.pty.chunks.push_back(b"\x1b[r".to_vec());
        read_pending_chunks(&mut event_loop, &mut state);
        assert_eq!(*terminal.lock().scroll_region(), Line(0)..Line(24));
    }

    #[test]
    fn shift_out_and_in_change_the_active_charset() {
        use crate::vte::ansi::CharsetIndex;

        let (mut event_loop, terminal) = event_loop(&[b"\x0e"]);
        assert_eq!(terminal.lock().active_charset(), CharsetIndex::G0);

        let mut state = State::default();
        read_pending_chunks(&mut event_loop, &mut state);
        assert_eq!(terminal.lock().active_charset(), CharsetIndex::G1);

        event_loop.pty.chunks.push_back(b"\x0f".to_vec());
        read_pending_chunks(&mut event_loop, &mut state);
        assert_eq!(terminal.lock().active_charset(), CharsetIndex::G0);
    }

    /// What a [`HashDropper`] was shown and told.
    #[derive(Default)]
    struct Seen {
        shown: Vec<Vec<u8>>,
        locked_while_shown: Vec<bool>,
        leased_while_parsed: Vec<bool>,
        held_back: Vec<usize>,
    }

    /// Filter double that drops every `#`.
    struct HashDropper {
        seen: Arc<Mutex<Seen>>,
        is_locked: Box<dyn Fn() -> bool + Send>,
        is_leased: Box<dyn Fn() -> bool + Send>,
        changed: bool,
    }

    impl<T> OutputFilter<T> for HashDropper {
        fn filter(&mut self, bytes: &[u8], output: &mut Vec<u8>) {
            let mut seen = self.seen.lock().unwrap();
            seen.shown.push(bytes.to_vec());
            seen.locked_while_shown.push((self.is_locked)());
            output.extend(bytes.iter().copied().filter(|byte| *byte != b'#'));
        }

        fn parsed(&mut self, _: &mut Term<T>, held_back: usize) -> bool {
            let mut seen = self.seen.lock().unwrap();
            seen.held_back.push(held_back);
            seen.leased_while_parsed.push((self.is_leased)());
            self.changed
        }
    }

    fn drop_hashes<U: EventListener + Send + 'static>(
        event_loop: &mut EventLoop<FakePty, U>,
        terminal: &Arc<FairMutex<Term<U>>>,
        changed: bool,
    ) -> Arc<Mutex<Seen>> {
        let seen = Arc::new(Mutex::new(Seen::default()));
        let terminal = terminal.clone();
        let leased_terminal = terminal.clone();
        event_loop.set_output_filter(Some(Box::new(HashDropper {
            seen: seen.clone(),
            // A lease keeps `lock` callers out as surely as the lock itself does.
            is_locked: Box::new(move || {
                terminal.is_leased() || terminal.try_lock_unfair().is_none()
            }),
            is_leased: Box::new(move || leased_terminal.is_leased()),
            changed,
        })));
        seen
    }

    fn first_cells<U>(terminal: &FairMutex<Term<U>>, count: usize) -> String {
        let term = terminal.lock();
        (0..count)
            .map(|column| term.grid()[crate::index::Line(0)][crate::index::Column(column)].c)
            .collect()
    }

    #[derive(Clone, Default)]
    struct Wakeups(Arc<Mutex<usize>>);

    impl EventListener for Wakeups {
        fn send_event(&self, event: Event) {
            if matches!(event, Event::Wakeup) {
                *self.0.lock().unwrap() += 1;
            }
        }
    }

    #[test]
    fn output_filter_rewrites_what_is_parsed_and_leaves_the_tap_alone() {
        let (mut event_loop, terminal) = event_loop(&[b"a#b", b"#c"]);
        let seen = drop_hashes(&mut event_loop, &terminal, false);
        let tapped = Arc::new(Mutex::new(Vec::new()));
        event_loop.set_output_tap(Some(Box::new({
            let tapped = tapped.clone();
            move |bytes| tapped.lock().unwrap().extend_from_slice(bytes)
        })));

        read_pending_chunks(&mut event_loop, &mut State::default());

        assert_eq!(first_cells(&terminal, 4), "abc ");
        assert_eq!(*tapped.lock().unwrap(), b"a#b#c");
        let seen = seen.lock().unwrap();
        assert_eq!(seen.shown, [b"a#b".to_vec(), b"#c".to_vec()]);
        // The second chunk is read after the first was parsed, and still not shown under the lock.
        assert_eq!(seen.locked_while_shown, [false, false]);
        // The lease given up for the filter is back before parsing, or `lock` callers could
        // keep the reader from the terminal for as long as they like.
        assert_eq!(seen.leased_while_parsed, [true, true]);
        assert_eq!(seen.held_back, [0, 0]);
    }

    #[test]
    fn output_filter_is_shown_each_byte_once_while_the_terminal_is_locked_elsewhere() {
        let (mut event_loop, terminal) = event_loop(&[b"a#", b"b"]);
        let seen = drop_hashes(&mut event_loop, &terminal, false);
        let taps = Arc::new(Mutex::new(Vec::new()));
        event_loop.set_output_tap(Some(Box::new({
            let taps = taps.clone();
            move |bytes| taps.lock().unwrap().push(bytes.to_vec())
        })));

        // Someone else holds the terminal until the PTY has nothing more to read, so both chunks
        // are read before either can be parsed.
        let (locked_tx, locked_rx) = mpsc::channel();
        let (release_tx, release_rx) = mpsc::channel();
        let (released_tx, released_rx) = mpsc::channel();
        let holder = std::thread::spawn({
            let terminal = terminal.clone();
            move || {
                let guard = terminal.lock_unfair();
                locked_tx.send(()).unwrap();
                release_rx.recv().unwrap();
                drop(guard);
                released_tx.send(()).unwrap();
            }
        });
        locked_rx.recv().unwrap();
        event_loop.pty.on_exhausted = Some(Box::new(move || {
            release_tx.send(()).unwrap();
            released_rx.recv().unwrap();
        }));

        read_pending_chunks(&mut event_loop, &mut State::default());
        holder.join().unwrap();

        assert_eq!(seen.lock().unwrap().shown, [b"a#".to_vec(), b"b".to_vec()]);
        assert_eq!(*taps.lock().unwrap(), [b"a#b".to_vec()]);
        assert_eq!(first_cells(&terminal, 3), "ab ");
    }

    #[test]
    fn output_filter_is_told_what_a_synchronized_update_holds_back() {
        let (mut event_loop, terminal) = event_loop(&[b"\x1b[?2026h#hello"]);
        let seen = drop_hashes(&mut event_loop, &terminal, false);
        let mut state = State::default();

        read_pending_chunks(&mut event_loop, &mut state);

        let held_back = state.parser.sync_bytes_count();
        assert!(held_back > 0);
        assert_eq!(seen.lock().unwrap().held_back, [held_back]);
        assert_eq!(first_cells(&terminal, 1), " ");

        // Once the update is given up on, nothing is held back and the filter is told so.
        event_loop.expire_synchronized_update(&mut state);

        assert_eq!(seen.lock().unwrap().held_back, [held_back, 0]);
        assert_eq!(first_cells(&terminal, 6), "hello ");
    }

    #[test]
    fn output_filter_change_wakes_the_listener_though_nothing_was_parsed() {
        for (changed, wakeups) in [(true, 1), (false, 0)] {
            let listener = Wakeups::default();
            let (mut event_loop, terminal) =
                event_loop_for(&[b"###"], listener.clone(), listener.clone());
            let seen = drop_hashes(&mut event_loop, &terminal, changed);

            let mut buf = [0u8; 4096];
            event_loop
                .pty_read::<io::Sink>(&mut State::default(), &mut buf, None)
                .expect("pty_read");

            assert_eq!(seen.lock().unwrap().shown, [b"###".to_vec()]);
            assert_eq!(*listener.0.lock().unwrap(), wakeups, "changed: {changed}");
        }
    }
}
