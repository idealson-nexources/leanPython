"""Executors running each task when it is submitted."""


class Future:
    def __init__(self):
        self._r = self._e = None
        self._done = False
        self._cbs = []

    def _run(self, f, a, k):
        try:
            self._r = f(*a, **k)
        except BaseException as e:
            self._e = e
        self._finish()

    def _finish(self):
        self._done = True
        for c in self._cbs:
            c(self)

    def set_result(self, r):
        self._r = r
        self._finish()

    def set_exception(self, e):
        self._e = e
        self._finish()

    def result(self, timeout=None):
        if self._e is not None:
            raise self._e
        return self._r

    def exception(self, timeout=None):
        return self._e

    def done(self):
        return self._done

    def running(self):
        return False
    cancelled = cancel = running

    def add_done_callback(self, f):
        f(self) if self._done else self._cbs.append(f)


class Executor:
    def __init__(self, max_workers=None, *a, **k):
        self._max_workers = max_workers

    def submit(self, f, /, *a, **k):
        r = Future()
        r._run(f, a, k)
        return r

    def map(self, f, *its, timeout=None, chunksize=1):
        fs = [self.submit(f, *a) for a in zip(*its)]
        return (x.result() for x in fs)

    def shutdown(self, wait=True, *, cancel_futures=False):
        pass

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        return False


class ThreadPoolExecutor(Executor):
    pass


class ProcessPoolExecutor(Executor):
    pass


TimeoutError = TimeoutError
FIRST_COMPLETED, FIRST_EXCEPTION, ALL_COMPLETED = "FIRST_COMPLETED", "FIRST_EXCEPTION", "ALL_COMPLETED"


def as_completed(fs, timeout=None):
    return iter(list(fs))


def wait(fs, timeout=None, return_when=ALL_COMPLETED):
    from collections import namedtuple
    return namedtuple("DoneAndNotDoneFutures", "done not_done")(set(fs), set())
