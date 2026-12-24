"""`njit` and friends: functions simply run interpreted."""


def njit(f=None, **kw):
    return f if callable(f) else lambda f: f


jit = vectorize = guvectorize = njit
prange = range
