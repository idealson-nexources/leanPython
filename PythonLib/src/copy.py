"""Shallow and deep copying."""
import types as _t


class Error(Exception):
    pass


error = Error
_ATOMIC = (type(None), type(...), type(NotImplemented), int, float, bool, complex, str, bytes, type, range, _t.FunctionType, _t.BuiltinFunctionType,
           property, _t.ModuleType)


def _atomic(x):
    t = type(x)
    return t in _ATOMIC or isinstance(x, type)


def _clone(x, cls):
    """New object of the same class and builtin value, without attributes."""
    for b in (dict, list, set, bytearray):
        if isinstance(x, b):
            y = b.__new__(cls)
            (y.update if b in (dict, set) else y.extend)(b.copy(x) if b is not bytearray else x)
            return y
    for b in (int, str, bytes, float, tuple, frozenset):
        if isinstance(x, b):
            return b.__new__(cls, b(x) if b is not tuple else tuple.__iter__(x))
    if isinstance(x, BaseException):
        return cls.__new__(cls, *x.args)
    return object.__new__(cls)


def _reduce(x):
    f = getattr(type(x), "__reduce_ex__", None)
    return f(x, 4) if f is not None else None


def copy(x):
    cls = type(x)
    if _atomic(x) or cls in (tuple, frozenset):
        return x
    if cls in (list, dict, set, bytearray):
        return x.copy()
    f = getattr(cls, "__copy__", None)
    if f is not None:
        return f(x)
    if hasattr(cls, "__getstate__") or hasattr(cls, "__setstate__") or hasattr(cls, "__getnewargs__"):
        return _rebuild(x, cls, _state(x))
    y = _clone(x, cls)
    if hasattr(x, "__dict__"):
        y.__dict__.update(x.__dict__)
    return y


def _state(x):
    f = getattr(type(x), "__getstate__", None)
    return f(x) if f is not None else dict(x.__dict__)


def _rebuild(x, cls, st):
    na = getattr(x, "__getnewargs__", None)
    y = cls.__new__(cls, *na()) if na is not None and not isinstance(x, tuple) else _clone(x, cls)
    if st is not None:
        if hasattr(y, "__setstate__"):
            y.__setstate__(st)
        elif isinstance(st, dict):
            y.__dict__.update(st)
    return y


def deepcopy(x, memo=None):
    if _atomic(x):
        return x
    if memo is None:
        memo = {}
    k = id(x)
    if k in memo:
        return memo[k][1]
    cls = type(x)
    f = getattr(cls, "__deepcopy__", None)
    if f is not None:
        y = f(x, memo)
    elif cls is list:
        y = []
        memo[k] = (x, y)
        for a in x:
            y.append(deepcopy(a, memo))
    elif cls is dict:
        y = {}
        memo[k] = (x, y)
        for a, b in x.items():
            y[deepcopy(a, memo)] = deepcopy(b, memo)
    elif cls is tuple:
        y = tuple([deepcopy(a, memo) for a in x])
        if all(a is b for a, b in zip(x, y)):
            y = x
    elif cls in (set, frozenset):
        y = cls([deepcopy(a, memo) for a in x])
    elif cls is bytearray:
        y = x.copy()
    elif cls is _t.MethodType:
        y = _t.MethodType(x.__func__, deepcopy(x.__self__, memo))
    else:
        y = _clone(x, cls)
        memo[k] = (x, y)
        if isinstance(x, dict):
            y.clear()
            for a, b in dict.items(x):
                dict.__setitem__(y, deepcopy(a, memo), deepcopy(b, memo))
        elif isinstance(x, list):
            y[:] = [deepcopy(a, memo) for a in x]
        elif isinstance(x, tuple):
            y = tuple.__new__(cls, [deepcopy(a, memo) for a in x])
        if hasattr(x, "__dict__"):
            st = deepcopy(_state(x), memo)
            if hasattr(y, "__setstate__"):
                y.__setstate__(st)
            elif st:
                y.__dict__.update(st)
    memo[k] = (x, y)
    return y


def replace(obj, /, **changes):
    f = getattr(type(obj), "__replace__", None)
    if f is None:
        import dataclasses
        return dataclasses.replace(obj, **changes)
    return f(obj, **changes)
