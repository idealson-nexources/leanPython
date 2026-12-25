# Built-in classes: which have room for weak references and a `__dict__`, and what a subclass may ask for in `__slots__`
import builtins, collections, functools, itertools, types, array, re, weakref, datetime, decimal, _thread, io, contextvars, operator, _struct, _random
seen = {}
for m in (builtins, collections, functools, itertools, types, array, re, weakref, datetime, decimal, _thread, io, contextvars, operator, _struct, _random):
    for n in dir(m):
        t = getattr(m, n)
        if isinstance(t, type) and (not t.__flags__ & 512 or t.__module__ == "builtins"): seen[t.__module__ + "." + t.__qualname__] = t
for n, t in sorted(seen.items()):
    if not t.__flags__ & 1024: print(n, t.__weakrefoffset__ != 0, t.__dictoffset__ != 0, "final"); continue
    r = []
    for s in "__weakref__", "__dict__":
        try: type("X", (t,), {"__slots__": (s,)}); r.append("ok")
        except Exception as e: r.append(str(e))
    print(n, t.__weakrefoffset__ != 0, t.__dictoffset__ != 0, r)
