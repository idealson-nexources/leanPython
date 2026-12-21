"""Metadata for `typing.Annotated`."""


def _mk(name, attr):
    def __init__(self, v):
        setattr(self, attr, v)
    return type(name, (), {"__init__": __init__, "__repr__": lambda self: f"{name}({attr}={getattr(self, attr)!r})",
                           "__eq__": lambda self, o: type(self) is type(o) and getattr(self, attr) == getattr(o, attr),
                           "__hash__": lambda self: hash(getattr(self, attr))})


Gt, Ge, Lt, Le = _mk("Gt", "gt"), _mk("Ge", "ge"), _mk("Lt", "lt"), _mk("Le", "le")
MultipleOf, MinLen, MaxLen = _mk("MultipleOf", "multiple_of"), _mk("MinLen", "min_length"), _mk("MaxLen", "max_length")


class Interval:
    def __init__(self, gt=None, ge=None, lt=None, le=None):
        self.gt, self.ge, self.lt, self.le = gt, ge, lt, le


class Len:
    def __init__(self, min_length=0, max_length=None):
        self.min_length, self.max_length = min_length, max_length


class Predicate:
    def __init__(self, func):
        self.func = func
