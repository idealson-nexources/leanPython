"""Context variables."""
_MISSING = object()


class Token:
    MISSING = _MISSING

    def __init__(self, var, old):
        self.var, self.old_value = var, old


class ContextVar:
    def __init__(self, name, *, default=_MISSING):
        self.name = name
        self._default = default

    def get(self, default=_MISSING):
        v = _ctx._d.get(self, _MISSING)
        if v is not _MISSING:
            return v
        if default is not _MISSING:
            return default
        if self._default is not _MISSING:
            return self._default
        raise LookupError(self)

    def set(self, v):
        t = Token(self, _ctx._d.get(self, _MISSING))
        _ctx._d[self] = v
        return t

    def reset(self, token):
        if token.old_value is _MISSING:
            _ctx._d.pop(self, None)
        else:
            _ctx._d[self] = token.old_value

    def __class_getitem__(cls, item):
        return cls

    def __repr__(self):
        return f"<ContextVar name={self.name!r}>"


class Context:
    def __init__(self):
        self._d = {}

    def run(self, f, /, *a, **k):
        global _ctx
        old, _ctx = _ctx, self
        try:
            return f(*a, **k)
        finally:
            _ctx = old

    def copy(self):
        c = Context()
        c._d = dict(self._d)
        return c

    def __getitem__(self, v):
        return self._d[v]

    def __contains__(self, v):
        return v in self._d

    def get(self, v, default=None):
        return self._d.get(v, default)

    def items(self):
        return self._d.items()

    def __iter__(self):
        return iter(self._d)

    def __len__(self):
        return len(self._d)


_ctx = Context()


def copy_context():
    return _ctx.copy()
