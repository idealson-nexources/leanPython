"""Dataclasses with validation."""
import dataclasses as _dc
import typing as _t
import pydantic as _p
import pydantic_core as _core


def dataclass(cls=None, /, *, config=None, **kw):
    def wrap(c):
        c = _dc.dataclass(c, **kw)
        init = c.__init__
        cfg = config or getattr(c, "__pydantic_config__", None) or {}

        def __init__(self, *a, **k):
            init(self, *a, **k)
            hints = _t.get_type_hints(type(self), include_extras=True)
            errs = []
            for f in _dc.fields(self):
                try:
                    v = _core.compile(_p._gen(hints[f.name], cfg, {}), cfg)(getattr(self, f.name), _p._DataState())
                    object.__setattr__(self, f.name, v)
                except _core.Invalid as e:
                    errs += _core.at(f.name, e.errs)
            if errs:
                raise _core.ValidationError(type(self).__name__, errs)
        c.__init__ = __init__
        return c
    return wrap if cls is None else wrap(cls)
