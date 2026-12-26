# The dicts of the built-in classes: special methods that a type has by itself, or finds in its base.
import _asyncio, _elementtree, _hashlib, _io, _struct, _thread, abc, array, ast, asyncio, collections, copy, csv, ctypes, decimal, functools, hashlib, inspect, io, itertools, mmap, operator, os, pickle, re, sqlite3, ssl, sys, types, typing, weakref, zoneinfo


def show(what, f):
    try:
        r = f()
        print(what, "->", re.sub("0x[0-9a-f]+", "0x", str(r)))
    except Exception as e:
        print(what, "->", type(e).__name__, e)


names = ["__await__", "__delattr__", "__dict__", "__ge__", "__get__", "__getattribute__", "__init__", "__instancecheck__", "__iter__", "__length_hint__", "__lt__", "__module__", "__ne__", "__new__", "__reduce__",
         "__reduce_ex__", "__repr__", "__setattr__", "__setstate__", "__sizeof__", "__subclasscheck__", "__weakref__", "_finalizing", "readable", "writable", "read", "flags", "traps", "digest_size", "result"]
async def co(): pass
c = co(); w = c.__await__(); c.close()
async def gen(): yield 1
g = gen()
od = collections.OrderedDict(a=1)
types_ = [_asyncio.Task, _asyncio.Future, array.array, ctypes._CFuncPtr, ExceptionGroup, type(w), type(g.asend(None)), type(g.athrow(ValueError)), types.MethodType, _io.BufferedWriter, _io.BufferedReader, _io.BufferedRWPair,
          _io.BufferedRandom, _io.FileIO, _io.TextIOWrapper, io.BytesIO, decimal.Context, types.UnionType, types.GenericAlias, type(od.items()), type(od.keys()), type(od.values()), bytes, tuple, memoryview, mmap.mmap,
          type(iter(collections.deque())), type(reversed(collections.deque())), _struct.unpack_iterator if hasattr(_struct, "unpack_iterator") else type(_struct.iter_unpack("b", b"")), type(iter(memoryview(b"a"))), type(os.scandir("/")),
          types.ClassMethodDescriptorType, type(hashlib.shake_128()), sqlite3.PrepareProtocol, sqlite3.Row, sqlite3.Error, sqlite3.DataError, ssl.SSLError, ssl.SSLZeroReturnError, csv.Error, _struct.Struct, functools.partial,
          operator.itemgetter, itertools.chain, ast.AST, ast.expr, ast.Name, ast.arg, re.Pattern, zoneinfo.ZoneInfo, type(sys.flags), typing.ParamSpecArgs, types.SimpleNamespace, io.UnsupportedOperation, ctypes.ArgumentError]
for t in types_:
    print(t.__module__, t.__qualname__, *[n for n in names if n in vars(t)])
    for n in names:
        if n in vars(t) and getattr(vars(t)[n], "__objclass__", t) is not t: print("  other owner", n)

for t in _asyncio.Task, functools.partial, ast.AST, re.Pattern:
    print(vars(t).get("__getattribute__"), vars(t).get("__iter__"), vars(t).get("__ge__"), vars(t).get("_state"))
print(ExceptionGroup.__module__, vars(ExceptionGroup)["__module__"], ExceptionGroup("a", [ValueError()]).__module__)
print(sys.flags.__module__ if hasattr(sys.flags, "__module__") else "none", type(sys.flags).__module__, hasattr(types.SimpleNamespace(), "__module__"))

# union types in isinstance
for u in int | str, int | None, int | list[int]:
    show(u, lambda: isinstance(1, u)); show(u, lambda: isinstance("", u)); show(u, lambda: isinstance(None, u)); show(u, lambda: issubclass(bool, u)); show(u, lambda: issubclass(1, u))
    show(u, lambda: isinstance(2.5, (float, u))); show(u, lambda: hasattr(u, "__instancecheck__")); show(u, lambda: u.__subclasscheck__(int))
class Meta(type):
    def __instancecheck__(self, x): return x == 5
class M(metaclass=Meta): pass
show("meta", lambda: (isinstance(5, M | str), isinstance(6, M | str), issubclass(M, M | str)))

# what cannot be pickled or copied
for x in (w, g.asend(None), iter(memoryview(b"a")), os.scandir("/"), _struct.iter_unpack("b", b"a"), vars(dict)["fromkeys"], io.BufferedRWPair(io.BytesIO(), io.BytesIO()), io.BytesIO().getbuffer(), aiter(g)):
    for p in 0, 2:
        show(type(x).__name__, lambda: x.__reduce_ex__(p))
    show(type(x).__name__, lambda: x.__reduce__())
    show(type(x).__name__, lambda: copy.copy(x))
    show(type(x).__name__, lambda: hasattr(x, "__setstate__"))

# sizes
for x in b"", b"abc", (), (1, 2), memoryview(b"abc"), mmap.mmap(-1, 10):
    print(type(x).__name__, x.__sizeof__(), sys.getsizeof(x), object.__sizeof__(x))

# `array` and `CFuncPtr` have no `__init__`
class A(array.array):
    def __init__(self, *a): super().__init__(*a)
show("array", lambda: A("i", [1]))
class A(array.array):
    def __init__(self, *a): super().__init__()
show("array", lambda: A("i", [1]))
class A(array.array): pass
show("array", lambda: A("i", [1]))
show("array", lambda: array.array("i", [1]).__init__(1))

# the attributes `flags` and `traps` of a context
ctx = decimal.Context()
show("ctx", lambda: (type(ctx.flags).__name__, ctx.traps[decimal.Overflow], ctx.prec))
show("ctx", lambda: decimal.Context.flags)
def put(n, v): setattr(ctx, n, v)
show("ctx", lambda: put("flags", {})); show("ctx", lambda: put("flags", 1)); show("ctx", lambda: put("nothing", 1)); show("ctx", lambda: put("prec", 5)); show("ctx", lambda: ctx.prec)
show("ctx", lambda: delattr(ctx, "flags")); show("ctx", lambda: delattr(ctx, "prec")); show("ctx", lambda: ctx.nothing)
class Ctx(decimal.Context):
    traps_seen = 1
show("ctx", lambda: (Ctx(prec=3).prec, Ctx().traps_seen, "flags" in dir(Ctx())))

# the member `_finalizing`
b = io.BufferedReader(io.BytesIO())
print(b._finalizing, vars(b), vars(io.TextIOWrapper)["_finalizing"])
def fin(v): b._finalizing = v
show("fin", lambda: fin(1)); show("fin", lambda: delattr(b, "_finalizing")); show("fin", lambda: fin(True)); print(b._finalizing)
show("fin", lambda: fin(False))
show("w", lambda: io.BufferedWriter(io.BytesIO()).read()); show("w", lambda: io.BufferedWriter(io.BytesIO()).readable()); show("r", lambda: io.BufferedReader(io.BytesIO()).writable())

# weak references of the nodes
for k in ast.AST, ast.expr, ast.Name, type("N", (ast.AST,), {}):
    show(k.__name__, lambda: weakref.ref(k())() is None)
print(k.__weakrefoffset__ != 0, ast.AST.__weakrefoffset__, "__weakref__" in vars(k))

async def main():
    t = asyncio.create_task(asyncio.sleep(0, 7))
    print(_asyncio.Task.done(t), _asyncio.Future.done(t), t._state); await t
    print(_asyncio.Task.result(t), t._result, _asyncio.Task._result.__get__(t))
    show("task", lambda: _asyncio.Task.done(asyncio.get_running_loop().create_future()))
    show("iter", lambda: list(type(iter(t))()))
asyncio.run(main())
