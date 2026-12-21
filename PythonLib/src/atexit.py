"""Exit handlers."""
_fns = []


def register(f, *a, **k):
    _fns.append((f, a, k))
    return f


def unregister(f):
    _fns[:] = [x for x in _fns if x[0] != f]


def _run_exitfuncs():
    while _fns:
        f, a, k = _fns.pop()
        f(*a, **k)
