# `__new__` of the built-in types: what it says of a first argument that is not one of its subclasses (`tp_new_wrapper`).
import _collections, builtins, contextvars, datetime, decimal, functools, itertools, operator, types


class Other: pass
class Mixin: pass
class Err(Mixin, ValueError): pass
class Text(Mixin, str): pass
seen = []
for m in builtins, _collections, types, itertools, functools, datetime, operator:
    for n in sorted(dir(m)):
        t = getattr(m, n)
        if not isinstance(t, type) or t in seen or t in (type, object): continue
        if issubclass(t, BaseException) and t is not BaseException: continue
        seen.append(t)
for t in seen:
    new = t.__dict__.get("__new__")
    if type(new) is not types.BuiltinFunctionType or t.__module__ in ("collections", "_collections"): continue
    for a in (), (5,), (Other,):
        try: print(t.__name__, "gives", type(new(*a)))
        except TypeError as e: print(t.__name__, e)
for t in object, BaseException, str, int:
    for c in Err, Text:
        try: print(t.__name__, "gives", type(t.__new__(c)).__name__)
        except TypeError as e: print(t.__name__, e)
print(repr(Err("a", 1)), repr(Text("b")))
