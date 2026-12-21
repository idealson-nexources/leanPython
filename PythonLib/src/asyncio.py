"""Asynchronous I/O: event loop, tasks, synchronisation primitives."""
import heapq as _heapq
import sys as _sys
import time as _time
from collections import deque as _deque
from contextlib import AbstractAsyncContextManager as _ACM
from types import GenericAlias as _GA
import contextvars as _cv


class CancelledError(BaseException):
    pass


class InvalidStateError(Exception):
    pass


class QueueEmpty(Exception):
    pass


class QueueFull(Exception):
    pass


class QueueShutDown(Exception):
    pass


class IncompleteReadError(EOFError):
    def __init__(self, partial, expected):
        super().__init__(f"{len(partial)} bytes read on a total of {expected!r} expected bytes")
        self.partial, self.expected = partial, expected


class LimitOverrunError(Exception):
    pass


TimeoutError = TimeoutError
FIRST_COMPLETED, FIRST_EXCEPTION, ALL_COMPLETED = "FIRST_COMPLETED", "FIRST_EXCEPTION", "ALL_COMPLETED"
_running = None


class Handle:
    def __init__(self, cb, args, loop=None, when=None, context=None):
        self._cb, self._args, self._when, self._cancelled = cb, args, when, False
        self._ctx = context

    def cancel(self):
        self._cancelled = True

    def cancelled(self):
        return self._cancelled

    def when(self):
        return self._when

    def _run(self):
        if self._ctx is None:
            self._cb(*self._args)
        else:
            self._ctx.run(self._cb, *self._args)


TimerHandle = Handle


class AbstractEventLoop:
    pass


class BaseEventLoop(AbstractEventLoop):
    def __init__(self):
        self._ready = _deque()
        self._timers = []
        self._seq = 0
        self._stopping = False
        self._closed = False
        self._exc_handler = None
        self._tasks = {}
        self._debug = False
        self._signals = {}

    def time(self):
        return _time.monotonic()

    def call_soon(self, cb, *args, context=None):
        self._check()
        h = Handle(cb, args, context=context)
        self._ready.append(h)
        return h
    call_soon_threadsafe = call_soon

    def call_later(self, delay, cb, *args, context=None):
        return self.call_at(self.time() + delay, cb, *args, context=context)

    def call_at(self, when, cb, *args, context=None):
        self._check()
        h = Handle(cb, args, when=when, context=context)
        self._seq += 1
        _heapq.heappush(self._timers, (when, self._seq, h))
        return h

    def create_future(self):
        return Future(loop=self)

    def create_task(self, coro, *, name=None, context=None):
        self._check()
        return Task(coro, loop=self, name=name, context=context)

    def _check(self):
        if self._closed:
            raise RuntimeError("Event loop is closed")

    def is_running(self):
        return _running is self

    def is_closed(self):
        return self._closed

    def stop(self):
        self._stopping = True

    def close(self):
        self._closed = True

    def get_debug(self):
        return self._debug

    def set_debug(self, v):
        self._debug = v

    def _once(self):
        if not self._ready:
            while self._timers and self._timers[0][2]._cancelled:
                _heapq.heappop(self._timers)
            if not self._timers:
                raise RuntimeError("Event loop is idle: every task is waiting and nothing can wake them")
            d = self._timers[0][0] - self.time()
            if d > 0:
                _time.sleep(d)
        now = self.time()
        while self._timers and self._timers[0][0] <= now:
            self._ready.append(_heapq.heappop(self._timers)[2])
        for _ in range(len(self._ready)):
            h = self._ready.popleft()
            if not h._cancelled:
                try:
                    h._run()
                except (SystemExit, KeyboardInterrupt):
                    raise
                except BaseException as e:
                    self.call_exception_handler({"message": f"Exception in callback {h._cb!r}", "exception": e})

    def run_forever(self):
        global _running
        self._check()
        if _running is not None:
            raise RuntimeError("This event loop is already running" if _running is self else "Cannot run the event loop while another loop is running")
        _running = self
        self._stopping = False
        try:
            while not self._stopping:
                self._once()
        finally:
            _running = None
            self._stopping = False

    def run_until_complete(self, fut):
        self._check()
        new = not isfuture(fut)
        fut = ensure_future(fut, loop=self)
        cb = lambda f: self.stop()
        fut.add_done_callback(cb)
        try:
            self.run_forever()
        finally:
            fut.remove_done_callback(cb)
        if not fut.done():
            raise RuntimeError("Event loop stopped before Future completed.")
        return fut.result()

    async def shutdown_asyncgens(self):
        pass

    async def shutdown_default_executor(self, timeout=None):
        pass

    def run_in_executor(self, executor, func, *args):
        f = self.create_future()
        try:
            f.set_result(func(*args))
        except BaseException as e:
            f.set_exception(e)
        return f

    def set_exception_handler(self, h):
        self._exc_handler = h

    def get_exception_handler(self):
        return self._exc_handler

    def default_exception_handler(self, ctx):
        import logging
        e = ctx.get("exception")
        logging.getLogger("asyncio").error(ctx.get("message") or "Unhandled exception in event loop", exc_info=e if e is not None else None)

    def call_exception_handler(self, ctx):
        if self._exc_handler is None:
            self.default_exception_handler(ctx)
        else:
            self._exc_handler(self, ctx)

    def add_signal_handler(self, sig, cb, *args):
        self._signals[sig] = (cb, args)

    def remove_signal_handler(self, sig):
        return self._signals.pop(sig, None) is not None

    async def create_connection(self, *a, **k):
        raise OSError("networking is not available")
    create_server = create_datagram_endpoint = sock_connect = sock_recv = sock_sendall = getaddrinfo = create_connection

    def __repr__(self):
        return f"<{type(self).__name__} running={self.is_running()} closed={self._closed} debug={self._debug}>"


SelectorEventLoop = BaseEventLoop


class Future:
    _state = "PENDING"

    def __init__(self, *, loop=None):
        self._loop = loop or get_event_loop()
        self._result = self._exception = None
        self._callbacks = []
        self._cancel_message = None
        self._log = False
        self._blocking = False
    __class_getitem__ = classmethod(_GA)

    def get_loop(self):
        return self._loop

    def cancelled(self):
        return self._state == "CANCELLED"

    def done(self):
        return self._state != "PENDING"

    def cancel(self, msg=None):
        if self.done():
            return False
        self._state = "CANCELLED"
        self._cancel_message = msg
        self._schedule()
        return True

    def _schedule(self):
        cbs, self._callbacks = self._callbacks, []
        for cb, ctx in cbs:
            self._loop.call_soon(cb, self, context=ctx)

    def _cancelled_error(self):
        e = CancelledError() if self._cancel_message is None else CancelledError(self._cancel_message)
        return e

    def result(self):
        if self._state == "CANCELLED":
            raise self._cancelled_error()
        if self._state != "FINISHED":
            raise InvalidStateError("Result is not set.")
        if self._exception is not None:
            raise self._exception
        return self._result

    def exception(self):
        if self._state == "CANCELLED":
            raise self._cancelled_error()
        if self._state != "FINISHED":
            raise InvalidStateError("Exception is not set.")
        return self._exception

    def add_done_callback(self, cb, *, context=None):
        if self.done():
            self._loop.call_soon(cb, self, context=context)
        else:
            self._callbacks.append((cb, context))

    def remove_done_callback(self, cb):
        n = len(self._callbacks)
        self._callbacks = [x for x in self._callbacks if x[0] != cb]
        return n - len(self._callbacks)

    def set_result(self, r):
        if self.done():
            raise InvalidStateError(f"{self._state}: {self!r}")
        self._result = r
        self._state = "FINISHED"
        self._schedule()

    def set_exception(self, e):
        if self.done():
            raise InvalidStateError(f"{self._state}: {self!r}")
        if isinstance(e, type):
            e = e()
        if isinstance(e, StopIteration):
            raise TypeError("StopIteration interacts badly with generators and cannot be raised into a Future")
        self._exception = e
        self._state = "FINISHED"
        self._schedule()

    def __await__(self):
        if not self.done():
            self._blocking = True
            yield self
        if not self.done():
            raise RuntimeError("await wasn't used with future")
        return self.result()
    __iter__ = __await__

    def __repr__(self):
        r = f" result={self._result!r}" if self._state == "FINISHED" and self._exception is None else (
            f" exception={self._exception!r}" if self._exception is not None else "")
        return f"<{type(self).__name__} {self._state.lower()}{r}>"


class Task(Future):
    _n = 0

    def __init__(self, coro, *, loop=None, name=None, context=None, eager_start=False):
        super().__init__(loop=loop)
        if not iscoroutine(coro):
            raise TypeError(f"a coroutine was expected, got {coro!r}")
        if name is None:
            Task._n += 1
            name = f"Task-{Task._n}"
        self._name = str(name)
        self._coro = coro
        self._waiting = None
        self._must_cancel = False
        self._cancel_requests = 0
        self._ctx = context if context is not None else _cv.copy_context()
        self._loop._tasks[id(self)] = self
        self._loop.call_soon(self._step, context=self._ctx)

    def get_name(self):
        return self._name

    def set_name(self, n):
        self._name = str(n)

    def get_coro(self):
        return self._coro

    def get_context(self):
        return self._ctx

    def set_result(self, r):
        raise RuntimeError("Task does not support set_result operation")

    def set_exception(self, e):
        raise RuntimeError("Task does not support set_exception operation")

    def cancel(self, msg=None):
        if self.done():
            return False
        self._cancel_requests += 1
        if self._waiting is not None and self._waiting.cancel(msg):
            return True
        self._must_cancel = True
        self._cancel_message = msg
        return True

    def cancelling(self):
        return self._cancel_requests

    def uncancel(self):
        if self._cancel_requests > 0:
            self._cancel_requests -= 1
            if self._cancel_requests == 0:
                self._must_cancel = False
        return self._cancel_requests

    def _finish(self):
        self._loop._tasks.pop(id(self), None)

    def _step(self, exc=None):
        global _current
        if self.done():
            return
        if self._must_cancel:
            if not isinstance(exc, CancelledError):
                exc = self._cancelled_error()
            self._must_cancel = False
        self._waiting = None
        old, _current = _current, self
        try:
            r = self._coro.send(None) if exc is None else self._coro.throw(exc)
        except StopIteration as e:
            self._finish()
            if self._must_cancel:
                self._must_cancel = False
                super().cancel(self._cancel_message)
            else:
                super().set_result(e.value)
        except CancelledError as e:
            self._finish()
            self._cancel_message = e.args[0] if e.args else None
            super().cancel(self._cancel_message)
        except (KeyboardInterrupt, SystemExit) as e:
            self._finish()
            super().set_exception(e)
            raise
        except BaseException as e:
            self._finish()
            super().set_exception(e)
        else:
            if r is None:
                self._loop.call_soon(self._step, context=self._ctx)
            elif isinstance(r, Future):
                if r is self:
                    self._loop.call_soon(self._step, RuntimeError(f"Task cannot await on itself: {self!r}"), context=self._ctx)
                else:
                    r._blocking = False
                    self._waiting = r
                    r.add_done_callback(self._wakeup, context=self._ctx)
                    if self._must_cancel and r.cancel(self._cancel_message):
                        self._must_cancel = False
            else:
                self._loop.call_soon(self._step, RuntimeError(f"Task got bad yield: {r!r}"), context=self._ctx)
        finally:
            _current = old

    def _wakeup(self, fut):
        if fut._state == "FINISHED" and fut._exception is None:
            self._step()
        else:
            try:
                fut.result()
            except BaseException as e:
                self._step(e)

    def __repr__(self):
        return f"<Task {self._state.lower() if self._state != 'FINISHED' else 'finished'} name={self._name!r} coro=<{getattr(self._coro, '__qualname__', '?')}()>>"


_current = None


def current_task(loop=None):
    return _current


def all_tasks(loop=None):
    return {t for t in (loop or get_running_loop())._tasks.values() if not t.done()}


def iscoroutine(o):
    return type(o).__name__ == "coroutine" or hasattr(o, "send") and hasattr(o, "throw") and hasattr(o, "__await__")


def iscoroutinefunction(f):
    import inspect
    return inspect.iscoroutinefunction(f) or getattr(f, "_is_coroutine", False) is True


def isfuture(o):
    return isinstance(o, Future)


def get_running_loop():
    if _running is None:
        raise RuntimeError("no running event loop")
    return _running


def _get_running_loop():
    return _running


_loop = None


def get_event_loop():
    global _loop
    if _running is not None:
        return _running
    if _loop is None or _loop._closed:
        _loop = BaseEventLoop()
    return _loop


def set_event_loop(l):
    global _loop
    _loop = l


def new_event_loop():
    return BaseEventLoop()


class DefaultEventLoopPolicy:
    get_event_loop = staticmethod(get_event_loop)
    set_event_loop = staticmethod(set_event_loop)
    new_event_loop = staticmethod(new_event_loop)


def get_event_loop_policy():
    return DefaultEventLoopPolicy()


def set_event_loop_policy(p):
    pass


async def _wrap(aw):
    return await aw


def ensure_future(o, *, loop=None):
    if isinstance(o, Future):
        return o
    if iscoroutine(o):
        return (loop or get_event_loop()).create_task(o)
    if hasattr(o, "__await__"):
        return (loop or get_event_loop()).create_task(_wrap(o))
    raise TypeError("An asyncio.Future, a coroutine or an awaitable is required")


def create_task(coro, *, name=None, context=None):
    return get_running_loop().create_task(coro, name=name, context=context)


class Runner:
    def __init__(self, *, debug=None, loop_factory=None):
        self._f = loop_factory or new_event_loop
        self._l = None

    def __enter__(self):
        self.get_loop()
        return self

    def __exit__(self, *exc):
        self.close()

    def get_loop(self):
        if self._l is None:
            self._l = self._f()
        return self._l

    def run(self, coro, *, context=None):
        if not iscoroutine(coro):
            raise ValueError(f"a coroutine was expected, got {coro!r}")
        if _running is not None:
            raise RuntimeError("Runner.run() cannot be called from a running event loop")
        return self.get_loop().run_until_complete(self.get_loop().create_task(coro, context=context))

    def close(self):
        l = self._l
        if l is not None and not l._closed:
            ts = [t for t in l._tasks.values() if not t.done()]
            for t in ts:
                t.cancel()
            if ts:
                l.run_until_complete(_gather_on(l, ts))
                for t in ts:
                    if not t.cancelled() and t.exception() is not None:
                        l.call_exception_handler({"message": "unhandled exception during asyncio.run() shutdown", "exception": t.exception()})
            l.close()


async def _gather_on(loop, ts):
    await gather(*ts, return_exceptions=True)


def run(main, *, debug=None, loop_factory=None):
    if _running is not None:
        raise RuntimeError("asyncio.run() cannot be called from a running event loop")
    with Runner(debug=debug, loop_factory=loop_factory) as r:
        return r.run(main)


class _Bare:
    def __await__(self):
        yield


async def sleep(delay, result=None):
    if delay <= 0:
        await _Bare()
        return result
    loop = get_running_loop()
    f = loop.create_future()
    h = loop.call_later(delay, lambda: f.done() or f.set_result(result))
    try:
        return await f
    finally:
        h.cancel()


class _Gathering(Future):
    def __init__(self, children, loop):
        super().__init__(loop=loop)
        self._children = children
        self._req = False

    def cancel(self, msg=None):
        if self.done():
            return False
        r = False
        for c in self._children:
            if c.cancel(msg):
                r = True
        if r:
            self._req = True
        return r


def gather(*aws, return_exceptions=False):
    loop = get_event_loop()
    if not aws:
        f = loop.create_future()
        f.set_result([])
        return f
    fs = []
    seen = {}
    for a in aws:
        k = id(a)
        if k not in seen:
            seen[k] = ensure_future(a, loop=loop)
        fs.append(seen[k])
    outer = _Gathering(fs, loop)
    left = len(seen)

    def done(f):
        nonlocal left
        left -= 1
        if outer.done():
            return
        if not return_exceptions:
            if f.cancelled():
                outer.set_exception(f._cancelled_error())
                return
            if f._exception is not None:
                outer.set_exception(f._exception)
                return
        if left == 0:
            res = []
            for x in fs:
                res.append(x._cancelled_error() if x.cancelled() else x._exception if x._exception is not None else x._result)
            if outer._req:
                outer.set_exception(fs[0]._cancelled_error())
            else:
                outer.set_result(res)
    for f in list(seen.values()):
        f.add_done_callback(done)
    return outer


def shield(aw):
    inner = ensure_future(aw)
    if inner.done():
        return inner
    outer = inner._loop.create_future()

    def done(f):
        if outer.done():
            return
        if f.cancelled():
            outer.cancel()
        elif f._exception is not None:
            outer.set_exception(f._exception)
        else:
            outer.set_result(f._result)
    inner.add_done_callback(done)
    return outer


async def wait(fs, *, timeout=None, return_when=ALL_COMPLETED):
    fs = set(fs)
    if not fs:
        raise ValueError("Set of Tasks/Futures is empty.")
    if any(iscoroutine(f) for f in fs):
        raise TypeError("Passing coroutines is forbidden, use tasks explicitly.")
    loop = get_running_loop()
    waiter = loop.create_future()

    def finished():
        d = [f for f in fs if f.done()]
        return len(d) == len(fs) or (d and return_when == FIRST_COMPLETED) or (
            return_when == FIRST_EXCEPTION and any(not f.cancelled() and f._exception is not None for f in d))

    def cb(f):
        if not waiter.done() and finished():
            waiter.set_result(None)
    if not finished():
        h = loop.call_later(timeout, lambda: waiter.done() or waiter.set_result(None)) if timeout is not None else None
        for f in fs:
            f.add_done_callback(cb)
        try:
            await waiter
        finally:
            if h:
                h.cancel()
            for f in fs:
                f.remove_done_callback(cb)
    return {f for f in fs if f.done()}, {f for f in fs if not f.done()}


class timeout(_ACM):
    def __init__(self, delay):
        self._delay = delay
        self._when = None
        self._h = None
        self._expired = False

    def _set(self, when):
        self._when = when
        if self._h:
            self._h.cancel()
        self._h = None if when is None else get_running_loop().call_at(when, self._fire)

    def _fire(self):
        self._expired = True
        self._task.cancel()

    async def __aenter__(self):
        self._task = current_task()
        if self._task is None:
            raise RuntimeError("Timeout should be used inside a task")
        self._cancelling = self._task.cancelling()
        self._set(self._start())
        return self

    def _start(self):
        return None if self._delay is None else get_running_loop().time() + self._delay

    async def __aexit__(self, typ, value, tb):
        if self._h:
            self._h.cancel()
        if self._expired and self._task.uncancel() <= self._cancelling and typ is not None and issubclass(typ, CancelledError):
            raise TimeoutError from value

    def when(self):
        return self._when

    def reschedule(self, when):
        self._set(when)

    def expired(self):
        return self._expired


class timeout_at(timeout):
    def _start(self):
        return self._delay


Timeout = timeout


async def wait_for(fut, timeout, *, _T=timeout):
    if timeout is not None and timeout <= 0:
        fut = ensure_future(fut)
        if fut.done():
            return fut.result()
        fut.cancel()
        try:
            await fut
        except CancelledError as e:
            raise TimeoutError from e
    async with _T(timeout):
        return await fut


def as_completed(fs, *, timeout=None):
    fs = [ensure_future(f) for f in set(fs)]
    q = Queue()
    for f in fs:
        f.add_done_callback(q.put_nowait)

    async def one():
        f = await (wait_for(q.get(), timeout) if timeout is not None else q.get())
        return f.result()
    for _ in fs:
        yield one()


async def to_thread(func, /, *args, **kw):
    await sleep(0)
    return func(*args, **kw)


def run_coroutine_threadsafe(coro, loop):
    return ensure_future(coro, loop=loop)


class TaskGroup:
    def __init__(self):
        self._entered = self._exiting = self._aborting = False
        self._tasks = set()
        self._errors = []
        self._base_error = None
        self._fut = None
        self._parent_cancel = False
        self._parent = None

    async def __aenter__(self):
        if self._entered:
            raise RuntimeError(f"TaskGroup {self!r} has already been entered")
        self._entered = True
        self._loop = get_running_loop()
        self._parent = current_task()
        return self

    def create_task(self, coro, *, name=None, context=None):
        if not self._entered:
            raise RuntimeError(f"TaskGroup {self!r} has not been entered")
        if self._exiting and not self._tasks:
            raise RuntimeError(f"TaskGroup {self!r} is finished")
        if self._aborting:
            raise RuntimeError(f"TaskGroup {self!r} is shutting down")
        t = self._loop.create_task(coro, name=name, context=context)
        self._tasks.add(t)
        t.add_done_callback(self._done)
        return t

    def _abort(self):
        self._aborting = True
        for t in self._tasks:
            if not t.done():
                t.cancel()

    def _done(self, t):
        self._tasks.discard(t)
        if self._fut is not None and not self._tasks and not self._fut.done():
            self._fut.set_result(True)
        if t.cancelled() or t._exception is None:
            return
        e = t._exception
        self._errors.append(e)
        if isinstance(e, (SystemExit, KeyboardInterrupt)) and self._base_error is None:
            self._base_error = e
        if self._parent.done():
            return
        if not self._aborting and not self._parent_cancel:
            self._abort()
            self._parent_cancel = True
            self._parent.cancel()

    async def __aexit__(self, et, exc, tb):
        self._exiting = True
        prop = exc if et is not None and issubclass(et, CancelledError) else None
        if self._parent_cancel and self._parent.uncancel() == 0:
            prop = None
        if et is not None and not self._aborting:
            self._abort()
        while self._tasks:
            self._fut = self._loop.create_future()
            try:
                await self._fut
            except CancelledError as e:
                if not self._aborting:
                    prop = e
                    self._abort()
            self._fut = None
        if self._parent_cancel and self._parent._must_cancel:
            self._parent.uncancel()
        if self._base_error is not None:
            raise self._base_error
        if prop is not None and not self._errors:
            raise prop
        if et is not None and not issubclass(et, CancelledError):
            self._errors.append(exc)
        if self._errors:
            raise BaseExceptionGroup("unhandled errors in a TaskGroup", self._errors)


class _Lockish:
    async def __aenter__(self):
        await self.acquire()

    async def __aexit__(self, *exc):
        self.release()

    async def _park(self):
        f = get_running_loop().create_future()
        self._waiters.append(f)
        try:
            await f
        finally:
            if f in self._waiters:
                self._waiters.remove(f)

    def _wake(self, n=1):
        for f in list(self._waiters):
            if n <= 0:
                break
            if not f.done():
                f.set_result(True)
                n -= 1


class Lock(_Lockish):
    def __init__(self):
        self._waiters = _deque()
        self._locked = False

    def locked(self):
        return self._locked

    async def acquire(self):
        if not self._locked and all(w.cancelled() for w in self._waiters):
            self._locked = True
            return True
        try:
            await self._park()
        except CancelledError:
            if not self._locked:
                self._wake()
            raise
        self._locked = True
        return True

    def release(self):
        if not self._locked:
            raise RuntimeError("Lock is not acquired.")
        self._locked = False
        self._wake()


class Event(_Lockish):
    def __init__(self):
        self._waiters = _deque()
        self._value = False

    def is_set(self):
        return self._value

    def set(self):
        self._value = True
        self._wake(len(self._waiters))

    def clear(self):
        self._value = False

    async def wait(self):
        if not self._value:
            await self._park()
        return True


class Condition(_Lockish):
    def __init__(self, lock=None):
        self._lock = lock or Lock()
        self._waiters = _deque()
        self.locked, self.acquire, self.release = self._lock.locked, self._lock.acquire, self._lock.release

    async def wait(self):
        if not self.locked():
            raise RuntimeError("cannot wait on un-acquired lock")
        self.release()
        try:
            await self._park()
            return True
        finally:
            await self.acquire()

    async def wait_for(self, predicate):
        while not (r := predicate()):
            await self.wait()
        return r

    def notify(self, n=1):
        if not self.locked():
            raise RuntimeError("cannot notify on un-acquired lock")
        self._wake(n)

    def notify_all(self):
        self.notify(len(self._waiters))


class Semaphore(_Lockish):
    def __init__(self, value=1):
        if value < 0:
            raise ValueError("Semaphore initial value must be >= 0")
        self._waiters = _deque()
        self._value = value

    def locked(self):
        return self._value == 0

    async def acquire(self):
        if self._value > 0 and not self._waiters:
            self._value -= 1
            return True
        await self._park()
        return True

    def release(self):
        for f in self._waiters:
            if not f.done():
                f.set_result(True)
                return
        self._value += 1


class BoundedSemaphore(Semaphore):
    def __init__(self, value=1):
        super().__init__(value)
        self._bound = value

    def release(self):
        if self._value >= self._bound:
            raise ValueError("BoundedSemaphore released too many times")
        super().release()


class Queue:
    def __init__(self, maxsize=0):
        self.maxsize = maxsize
        self._getters, self._putters = _Lockish(), _Lockish()
        self._getters._waiters, self._putters._waiters = _deque(), _deque()
        self._unfinished = 0
        self._fin = Event()
        self._fin.set()
        self._init(maxsize)
    __class_getitem__ = classmethod(_GA)

    def _init(self, maxsize):
        self._queue = _deque()

    def _put(self, x):
        self._queue.append(x)

    def _get(self):
        return self._queue.popleft()

    def qsize(self):
        return len(self._queue)

    def empty(self):
        return not self._queue

    def full(self):
        return 0 < self.maxsize <= len(self._queue)

    async def put(self, x):
        while self.full():
            await self._putters._park()
        self.put_nowait(x)

    def put_nowait(self, x):
        if self.full():
            raise QueueFull
        self._put(x)
        self._unfinished += 1
        self._fin.clear()
        self._getters._wake()

    async def get(self):
        while not self._queue:
            await self._getters._park()
        return self.get_nowait()

    def get_nowait(self):
        if not self._queue:
            raise QueueEmpty
        x = self._get()
        self._putters._wake()
        return x

    def task_done(self):
        if self._unfinished <= 0:
            raise ValueError("task_done() called too many times")
        self._unfinished -= 1
        if self._unfinished == 0:
            self._fin.set()

    async def join(self):
        if self._unfinished > 0:
            await self._fin.wait()


class PriorityQueue(Queue):
    def _init(self, maxsize):
        self._queue = []

    def _put(self, x):
        _heapq.heappush(self._queue, x)

    def _get(self):
        return _heapq.heappop(self._queue)


class LifoQueue(Queue):
    def _init(self, maxsize):
        self._queue = []

    def _get(self):
        return self._queue.pop()


class BaseTransport:
    def __init__(self, extra=None): self._extra = extra or {}
    def get_extra_info(self, name, default=None): return self._extra.get(name, default)
    def is_closing(self): raise NotImplementedError
    def close(self): raise NotImplementedError
    def set_protocol(self, protocol): raise NotImplementedError
    def get_protocol(self): raise NotImplementedError


class Transport(BaseTransport):
    def write(self, data): raise NotImplementedError
    def writelines(self, parts): self.write(b"".join(parts))
    def write_eof(self): raise NotImplementedError
    def can_write_eof(self): raise NotImplementedError
    def abort(self): raise NotImplementedError
    def pause_reading(self): raise NotImplementedError
    def resume_reading(self): raise NotImplementedError


class DatagramTransport(BaseTransport):
    def sendto(self, data, addr=None): raise NotImplementedError
    def abort(self): raise NotImplementedError


class BaseProtocol:
    def connection_made(self, transport):
        pass

    def connection_lost(self, exc):
        pass


class Protocol(BaseProtocol):
    def data_received(self, data):
        pass

    def eof_received(self):
        pass


class DatagramProtocol(BaseProtocol):
    def datagram_received(self, data, addr):
        pass


class Server:
    pass


class StreamReader(_Lockish):
    def __init__(self, limit=65536, loop=None):
        self._waiters = _deque()
        self._b = bytearray()
        self._eof = False
        self._exc = None

    def feed_data(self, data):
        self._b += data
        self._wake(len(self._waiters))

    def feed_eof(self):
        self._eof = True
        self._wake(len(self._waiters))

    def set_exception(self, e):
        self._exc = e
        self._wake(len(self._waiters))

    def at_eof(self):
        return self._eof and not self._b

    async def _more(self):
        if self._exc is not None:
            raise self._exc
        await self._park()
        if self._exc is not None:
            raise self._exc

    def _take(self, n):
        r = bytes(self._b[:n])
        del self._b[:n]
        return r

    async def read(self, n=-1):
        if n == 0:
            return b""
        if n < 0:
            while not self._eof:
                await self._more()
            return self._take(len(self._b))
        while not self._b and not self._eof:
            await self._more()
        return self._take(n)

    async def readexactly(self, n):
        while len(self._b) < n:
            if self._eof:
                raise IncompleteReadError(self._take(n), n)
            await self._more()
        return self._take(n)

    async def readuntil(self, separator=b"\n"):
        while (i := self._b.find(separator)) < 0:
            if self._eof:
                raise IncompleteReadError(self._take(len(self._b)), None)
            await self._more()
        return self._take(i + len(separator))

    async def readline(self):
        try:
            return await self.readuntil(b"\n")
        except IncompleteReadError as e:
            return e.partial


class StreamWriter:
    def __init__(self, transport, protocol=None, reader=None, loop=None):
        self.transport = transport

    def write(self, data):
        self.transport.write(data)

    def writelines(self, ds):
        for d in ds:
            self.write(d)

    async def drain(self):
        await sleep(0)

    def close(self):
        self.transport.close()

    def is_closing(self):
        return self.transport.is_closing()

    async def wait_closed(self):
        pass

    def get_extra_info(self, name, default=None):
        return self.transport.get_extra_info(name, default)

    def can_write_eof(self):
        return True

    def write_eof(self):
        pass


async def open_connection(host=None, port=None, **kw):
    raise OSError("networking is not available")


async def start_server(cb, host=None, port=None, **kw):
    raise OSError("networking is not available")


async def create_subprocess_exec(*args, stdin=None, stdout=None, stderr=None, **kw):
    import subprocess
    p = subprocess.Popen(list(args), stdout=stdout, stderr=stderr, **kw)

    class P:
        returncode = None

        async def communicate(self, input=None):
            r = p.communicate(input)
            self.returncode = p.returncode
            return r

        async def wait(self):
            await self.communicate()
            return self.returncode
    return P()
