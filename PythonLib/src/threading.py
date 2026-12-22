"""Threads, run to completion when started; locks are bookkeeping only."""
import time as _time

TIMEOUT_MAX = 9223372036.0
ThreadError = RuntimeError


def _stuck(what):
    raise RuntimeError(f"deadlock: {what}, and threads do not run concurrently in this interpreter")


class Lock:
    def __init__(self):
        self._n = 0

    def acquire(self, blocking=True, timeout=-1):
        if self._n:
            if blocking and timeout < 0:
                _stuck("the lock is already held")
            return False
        self._n = 1
        return True

    def release(self):
        if not self._n:
            raise RuntimeError("release unlocked lock")
        self._n = 0

    def locked(self):
        return self._n > 0

    def __enter__(self):
        self.acquire()
        return True

    def __exit__(self, *exc):
        self.release()


class RLock(Lock):
    def acquire(self, blocking=True, timeout=-1):
        self._n += 1
        return True

    def release(self):
        if not self._n:
            raise RuntimeError("cannot release un-acquired lock")
        self._n -= 1


class Condition:
    def __init__(self, lock=None):
        self._lock = lock or RLock()
        self.acquire, self.release = self._lock.acquire, self._lock.release

    def __enter__(self):
        return self._lock.__enter__()

    def __exit__(self, *exc):
        self._lock.__exit__(*exc)

    def wait(self, timeout=None):
        if timeout is None:
            _stuck("no other thread can notify this condition")
        _time.sleep(max(timeout, 0))
        return False

    def wait_for(self, predicate, timeout=None):
        r = predicate()
        if not r:
            self.wait(timeout)
            r = predicate()
        return r

    def notify(self, n=1):
        pass

    def notify_all(self):
        pass


class Event:
    def __init__(self):
        self._f = False

    def is_set(self):
        return self._f
    isSet = is_set

    def set(self):
        self._f = True

    def clear(self):
        self._f = False

    def wait(self, timeout=None):
        if not self._f:
            if timeout is None:
                _stuck("no other thread can set this event")
            _time.sleep(max(timeout, 0))
        return self._f


class Semaphore:
    def __init__(self, value=1):
        self._value = value

    def acquire(self, blocking=True, timeout=None):
        if self._value <= 0:
            if blocking and timeout is None:
                _stuck("the semaphore is exhausted")
            return False
        self._value -= 1
        return True

    def release(self, n=1):
        self._value += n

    def __enter__(self):
        return self.acquire()

    def __exit__(self, *exc):
        self.release()


BoundedSemaphore = Semaphore


class Thread:
    _count = 0

    def __init__(self, group=None, target=None, name=None, args=(), kwargs=None, *, daemon=None):
        if name is None:
            Thread._count += 1
            name = f"Thread-{Thread._count}" + (f" ({target.__name__})" if target is not None and hasattr(target, "__name__") else "")
        self.name = name
        self.daemon = bool(daemon)
        self.ident = None
        self._target, self._args, self._kwargs = target, args, kwargs or {}
        self._alive = False

    native_id = property(lambda s: s.ident)

    def run(self):
        if self._target is not None:
            self._target(*self._args, **self._kwargs)

    def start(self):
        global _current
        if self.ident is not None:
            raise RuntimeError("threads can only be started once")
        self.ident = id(self)
        old, _current = _current, self
        self._alive = True
        try:
            self.run()
        except SystemExit:
            pass
        except BaseException as e:
            excepthook(ExceptHookArgs(type(e), e, e.__traceback__, self))
        finally:
            self._alive = False
            _current = old

    def join(self, timeout=None):
        if self.ident is None:
            raise RuntimeError("cannot join thread before it is started")

    def is_alive(self):
        return self._alive

    def __repr__(self):
        return f"<{type(self).__name__}({self.name}, {'started' if self._alive else 'stopped' if self.ident else 'initial'})>"


class ExceptHookArgs:
    def __init__(self, t, v, tb, thread):
        self.exc_type, self.exc_value, self.exc_traceback, self.thread = t, v, tb, thread


def excepthook(args):
    import sys
    import traceback
    sys.stderr.write(f"Exception in thread {args.thread.name}:\n" + "".join(traceback.format_exception(args.exc_value)))


class Timer(Thread):
    def __init__(self, interval, function, args=None, kwargs=None):
        super().__init__(target=function, args=args or (), kwargs=kwargs)
        self.interval = interval
        self._cancelled = False

    def cancel(self):
        self._cancelled = True

    def run(self):
        _time.sleep(self.interval)
        if not self._cancelled:
            super().run()


class local:
    pass


_main = Thread(name="MainThread")
_main.ident = 1
_main._alive = True
_current = _main


def current_thread():
    return _current


currentThread = current_thread


def main_thread():
    return _main


def get_ident():
    return _current.ident


get_native_id = get_ident


def active_count():
    return 1


def enumerate():
    return [_current]
