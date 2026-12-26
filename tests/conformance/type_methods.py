# methods that the built-in types have of their own, or do not have; what their objects refer to
import warnings
warnings.simplefilter("ignore")
import collections.abc as A, ctypes, copy, pickle, io, types, decimal, weakref, contextvars, struct, array, datetime
def t(n, f):
    try: r = f()
    except Exception as e: r = type(e).__name__ + ": " + str(e)
    print(n, "->", r)
def g(): yield
async def c(): pass
async def ag(): yield
class S(ctypes.Structure): _fields_ = [("a", ctypes.c_int)]
for o in S(), ctypes.c_int(), (ctypes.c_int * 2)(), ctypes.pointer(ctypes.c_int()): t(type(o).__name__, lambda: (isinstance(o, A.Buffer), o.__buffer__(0).nbytes))
import warnings; warnings.simplefilter("ignore"); co = c(); a = ag(); ge = g()
for o in ge, co, a: t(type(o).__name__, lambda: (hasattr(o, "__del__"), o.__del__()))
for n, d in {"vals": {}.values(), "mv": memoryview(b"a"), "getset": type.__dict__["__name__"], "cmd": dict.__dict__["fromkeys"], "mem": types.FunctionType.__closure__, "mvi": iter(memoryview(b"a")), "di": iter({1: 2}), "si": iter({1}), "lines": g.__code__.co_lines(), "pos": g.__code__.co_positions(), "ai": iter(array.array("b")), "ode": __import__("collections").OrderedDict(a=1).keys(), "ref": weakref.ref(g), "code": g.__code__}.items():
    for m in ("__contains__", "__eq__", "__reduce__", "__setstate__", "__length_hint__", "__sizeof__", "__reversed__"):
        t(n + m, lambda: hasattr(d, m))
    t(n + " pickle", lambda: len(pickle.dumps(d)) > 0)
    t(n + " copy", lambda: type(copy.copy(d)))
    t(n + " eq", lambda: (d == d, d == 5, type(d).__eq__(d, 5), type(d).__lt__(d, d)))
    t(n + " contains", lambda: 1 in d)
for x in Exception, KeyError, OSError, UnicodeDecodeError: t(x.__name__, lambda: ("__new__" in vars(x), "__init__" in vars(x), x.__new__(x, "a", [ValueError()])))
class E(Exception):
    def __new__(cls, *a): return Exception.__dict__["__new__"](cls, *a)
t("E", lambda: E(5).args)
for m in (len, [].append, (1).__add__, S.__init__, E("a").with_traceback, (lambda: 0).__get__(5)):
    for op in "__eq__", "__ne__", "__lt__", "__hash__": t(type(m).__name__ + op, lambda: (op in type(m).__dict__, type(m).__dict__[op](m, m) if op != "__hash__" else type(m).__dict__[op](m) == hash(m)))
t("mdesc", lambda: isinstance((lambda: 0).__get__(5), A.Hashable))
t("vals hash", lambda: hash({}.values()) == 0)
t("keys hash", lambda: hash({}.keys()))
t("ctxhash", lambda: hash(contextvars.Context()))
t("zoo", lambda: [k for k in ("__get__", "__set__", "__delete__") if hasattr((lambda: 0).__get__(5), k)])
import types, warnings
warnings.simplefilter("ignore")
objs = [NotImplemented, ..., None, True, 5, 1.5, 2j, "a", b"b", bytearray(b"c"), [1], (1,), {1: 2}, {1}, frozenset({1}), range(3), slice(1), memoryview(b"a"), int, len, [].append, str.join, str.__add__, "a".__add__, types.SimpleNamespace(a=1), list[int], int | str, property(), staticmethod(len), classmethod(len), type("X", (), {}), Exception("e"), {}.keys(), {1: 2}.values(), {1: 2}.items(), types.MappingProxyType({}), zip(), map(len, []), enumerate([]), iter([]), (i for i in []), super(int, 5), type.__dict__["__name__"], type.__dict__["__mro__"], (lambda: 0), types.CellType(1), object()]
import re
f = lambda s: re.sub("0x[0-9a-f]+", "0x", s)
for o in objs:
    t = type(o)
    r = []
    for g in (lambda: o.__repr__(), lambda: t.__repr__(o), lambda: o.__str__(), lambda: o.__format__(""), lambda: o.__reduce__() if t.__name__ in ("NotImplementedType", "ellipsis") else 0, lambda: o.__bool__(), lambda: t.__dict__["__repr__"](o)):
        try: r.append(f(str(g())))
        except Exception as e: r.append(type(e).__name__ + " " + f(str(e)))
    print(t.__name__, r)
class MM(types.ModuleType): pass
class SS(super): pass
m = MM("mm"); print(repr(m), m.__repr__(), types.ModuleType.__repr__(m), types.ModuleType.__repr__(types.ModuleType("k")))
s = SS(int, 5); print(f(repr(s)), super.__repr__(s))
for o in [1].append, "".join, m.__init__, types.FunctionType(show.__code__, {}) if "show" in globals() else (lambda: 1), object().__repr__, int.from_bytes, dict.fromkeys, str.maketrans:
    print(f(repr(o)), f(o.__repr__()) == f(repr(o)), f(type(o).__repr__(o)) == f(repr(o)))
for v in [], (), {}, set(), b"", bytearray(), range(2), None, ..., len, memoryview(b""), {}.keys(), slice(1), type, m:
    for spec in "", "5", ">5":
        for g in (lambda: format(v, spec), lambda: v.__format__(spec) if v is not type else 0, lambda: "{:{}}".format(v, spec), lambda: f"{v:{spec}}"):
            try: print(re.sub("0x[0-9a-f]+", "", g()) if g() != 0 else 0, end=" ")
            except Exception as e: print(type(e).__name__, e, end=" ")
    print()
class L(list):
    def __str__(s): return "mine"
print(format(L()), f"{L()}", f"{L():}", L().__format__(""))
import gc
x = [4, 5]
def show(n, o): print(n, [type(r).__name__ for r in gc.get_referents(o)], any(r is x for r in gc.get_referents(o)))
show("listiter", iter(x)); show("rev", reversed(x)); show("enum", enumerate(x)); show("tupleiter", iter((x,))); show("zip", zip(x)); d = {"a": x}
show("dictiter", iter(d)); show("values", iter(d.values())); show("view", d.values()); show("setiter", iter({1})); show("slice", slice(x))
show("callable_iter", iter(lambda: 1, 2)); show("super", super(int, 5))
