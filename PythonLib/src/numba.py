"""`njit` and `jit`: the function runs as it is, in Python. Its integers have no 64-bit limit then, where those of numba wrap around."""


def njit(f=None, **kw):
    return f if callable(f) else lambda f: f


jit = njit
prange = range


def __getattr__(name):
    if name.startswith("__"):
        raise AttributeError(name)
    raise NotImplementedError(f"numba (the replacement of LeanPython): {name}")
