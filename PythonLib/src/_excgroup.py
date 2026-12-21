"""Exception groups (loaded the first time one is needed)."""
import builtins

_Base = __patch_target__ = None
from _tools import exc_group_base as _base

_Base = _base()


def _init(cls, message, excs):
    if not isinstance(message, str):
        raise TypeError(f"argument 1 must be str, not {type(message).__name__}")
    try:
        excs = tuple(excs)
    except TypeError:
        raise TypeError("second argument (exceptions) must be a sequence") from None
    if not excs:
        raise ValueError("second argument (exceptions) must be a non-empty sequence")
    for i, e in enumerate(excs):
        if not isinstance(e, BaseException):
            raise ValueError(f"Item {i} of second argument (exceptions) is not an exception")
    if cls is _Base and all(isinstance(e, Exception) for e in excs):
        cls = ExceptionGroup
    elif issubclass(cls, Exception):
        for e in excs:
            if not isinstance(e, Exception):
                raise TypeError("Cannot nest BaseExceptions in an ExceptionGroup")
    self = BaseException.__new__(cls, message, excs)
    self.message = message
    self.exceptions = excs
    return self


def _str(self):
    n = len(self.exceptions)
    return f"{self.message} ({n} sub-exception{'s' if n != 1 else ''})"


def _repr(self):
    return f"{type(self).__name__}({self.message!r}, {list(self.exceptions)!r})"


def _derive(self, excs):
    return _Base(self.message, excs)


def _copy_meta(src, dst):
    dst.__cause__ = src.__cause__
    dst.__context__ = src.__context__
    dst.__traceback__ = src.__traceback__
    if hasattr(src, "__notes__"):
        dst.__notes__ = list(src.__notes__)
    return dst


def _pred(cond):
    if isinstance(cond, type) or isinstance(cond, tuple):
        return lambda e: isinstance(e, cond)
    return cond


def _split(self, cond):
    test = _pred(cond)
    if test(self):
        return self, None
    yes, no = [], []
    for e in self.exceptions:
        if isinstance(e, _Base):
            a, b = e.split(cond)
            if a is not None:
                yes.append(a)
            if b is not None:
                no.append(b)
        elif test(e):
            yes.append(e)
        else:
            no.append(e)
    mk = lambda l: _copy_meta(self, self.derive(l)) if l else None
    return mk(yes), mk(no)


def _subgroup(self, cond):
    return self.split(cond)[0]


for _n, _f in dict(__str__=_str, __repr__=_repr, derive=_derive, split=_split, subgroup=_subgroup).items():
    __patch__(_Base, _n, _f)
__patch__(_Base, "__new__", staticmethod(_init))
__patch__(_Base, "__init__", lambda self, *a: None)
__patch__(_Base, "__class_getitem__", classmethod(lambda cls, item: cls))


class ExceptionGroup(_Base, Exception):
    pass


ExceptionGroup.__module__ = "builtins"
builtins.BaseExceptionGroup = _Base
builtins.ExceptionGroup = ExceptionGroup
