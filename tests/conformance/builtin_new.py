# `tp_new` and `tp_dealloc` of the built-in classes, which `vars` does not show as `__new__` and `__del__`.
import _asyncio, _csv, _io, _sre, _thread, array, collections, copy, ctypes, datetime, decimal, functools, hashlib, inspect, io, os, pickle, re, select, sqlite3, struct, sys, symtable, types, unicodedata, weakref, zlib, mmap, gc, ssl, contextvars, socket, itertools, typing
import xml.parsers.expat


def show(what, f):
    try:
        r = f()
        print(what, "->", re.sub("0x[0-9a-f]+", "0x", str(r)) if type(r) in (bool, str, int, tuple, list, type(None)) else type(r).__name__)
    except Exception as e:
        print(what, "->", type(e).__name__, e)


class T: pass


p = weakref.proxy(T())
con = sqlite3.connect(":memory:")
closed = [type(re.match("a", "a")), type(re.compile("a")), type(re.compile("a").scanner("a")), type(_thread.allocate_lock()), type(_csv.reader([])), type(_csv.writer(io.StringIO())),
          type(hashlib.md5()), type(hashlib.new("md5")), type(zlib.compressobj()), type(zlib.decompressobj()), type(select.poll()), type(iter(array.array("b"))), type(struct.iter_unpack("b", b"")),
          type(xml.parsers.expat.ParserCreate()), type(sys.flags), type(sys.version_info), type(unicodedata.ucd_3_2_0), type(functools.cmp_to_key(max)), type(decimal.localcontext()), weakref.ProxyType,
          weakref.CallableProxyType, type(next(os.scandir("/"))), type(os.scandir("/")), type(datetime.datetime_CAPI), sqlite3.Blob, ssl.SSLSession, type(io.BytesIO().getbuffer().obj),
          type(symtable.symtable("a", "", "exec")._table), type(iter(_asyncio.Future(loop=types.SimpleNamespace(get_debug=lambda: False))))]
opened = [io.BufferedReader, io.BufferedWriter, io.BufferedRandom, io.BufferedRWPair, io.TextIOWrapper, io.IncrementalNewlineDecoder, sqlite3.Connection, sqlite3.Cursor, collections.OrderedDict,
          collections.defaultdict]
for c in closed + opened:
    n = f"{c.__module__}.{c.__qualname__}"
    base = c.__base__
    print(n, base.__name__, "__new__" in vars(c), "__del__" in vars(c), c.__new__ is base.__new__, c.__new__.__qualname__)
    if c in closed:
        show(n, lambda: c())
        show(n, lambda: c(1, x=2))
    show("new " + n, lambda: base.__new__(c))
    show("sig " + n, lambda: str(inspect.signature(c)))
    show("reduce " + n, lambda: object.__reduce_ex__(base.__new__(c), 2))

for c, a in ((io.BufferedReader, (io.BytesIO(b"abc"),)), (io.TextIOWrapper, (io.BytesIO(b"abc"),)), (sqlite3.Connection, (":memory:",)), (sqlite3.Cursor, (con,)), (collections.OrderedDict, ([(1, 2)],)),
             (collections.defaultdict, (int, {1: 2}))):
    class S(c):
        def __new__(cls, *args):
            print("new", len(args))
            return super().__new__(cls, *args)
    class M(T, c): pass
    class I(c):
        def __init__(self, *args):
            print("init", len(args))
            super().__init__(*args)
    for k in S, M, I:
        show(k.__name__ + " " + c.__name__, lambda: k(*a))
    show("raw " + c.__name__, lambda: getattr(c.__new__(c, 1, 2, 3), "read", len)())
    show("other " + c.__name__, lambda: int.__new__(c))
show("dict", lambda: dict.__new__(collections.OrderedDict, 1, 2) == {})
show("dict", lambda: type(dict.__new__(collections.OrderedDict)).__name__)
show("order", lambda: (o := dict.__new__(collections.OrderedDict), o.update(b=1, a=2), o.move_to_end("b"), str(o))[-1])
show("default", lambda: repr(copy.copy(collections.defaultdict(list, {1: 2}))) + repr(pickle.loads(pickle.dumps(collections.defaultdict(list, {1: 2})))))
show("order", lambda: repr(copy.deepcopy(collections.OrderedDict(a=[]))) + repr(pickle.loads(pickle.dumps(collections.OrderedDict(a=1)))))

# what `tp_dealloc` frees, with a `__del__` written in Python, that may bring the object back
kept = []
class Map(mmap.mmap):
    def __del__(self):
        print("del", self.closed, len(self))
        if len(kept) < 1: kept.append(self)
m = Map(-1, 10); m[:3] = b"abc"; del m
print(kept[0][:3], kept[0].closed)
kept.clear()
gc.collect()
class Cur(sqlite3.Cursor):
    def __del__(self): print("end of a cursor")
con.execute("create table t(a)"); con.executemany("insert into t values(?)", [(i,) for i in range(5)]); con.commit()
c = Cur(con); print(next(c.execute("select a from t"))); del c
con.execute("drop table t"); print("dropped")
for c in (ssl.MemoryBIO, ssl.SSLContext, mmap.mmap, sqlite3.Cursor, sqlite3.Blob):
    print(c.__name__, hasattr(c, "__del__"), gc.is_finalized(c.__new__(c)) if c is ssl.MemoryBIO else "")

# types that only the interpreter makes
def g(): yield
async def ag(): yield
for x in g(), ag(), g.__code__, print, str.join, str.__add__, "".__add__, type.__dict__["__name__"], type.__dict__, iter([]), iter({}), {}.keys(), sys._getframe(), int | str, collections.OrderedDict().items(), iter(int, 1):
    n = type(x).__name__
    show(n, lambda: type(x)()); show(n, lambda: object.__new__(type(x))); show(n, lambda: object.__reduce_ex__(x, 2))
show("function", lambda: types.FunctionType()); show("function", lambda: types.FunctionType(g.__code__)); show("base", lambda: _io._IOBase(1)); show("cursor", lambda: sqlite3.Cursor()); show("cursor", lambda: sqlite3.Cursor(1, 2))
show("cursor", lambda: sqlite3.Cursor(con, x=1))

# in a cycle, where the `__del__` of one brings another back
class Cur(sqlite3.Cursor):
    def __init__(self, con, name, back=False):
        super().__init__(con); self.name, self.back = name, back
    def __del__(self):
        print("del", self.name, self.fetchone())
        if self.back: kept.append(self.other)
for back in False, True:
    con.execute("create table u(a)"); con.executemany("insert into u values(?)", [(i,) for i in range(5)]); con.commit()
    a, b = Cur(con, "a", back), Cur(con, "b")
    a.other, b.other = b, a
    for x in a, b: next(x.execute("select a from u"))
    del a, b, x
    gc.collect()
    show("drop", lambda: con.execute("drop table u").fetchone())
    for x in kept: print(x.name, x.fetchone())
    x = None; kept.clear(); gc.collect()
    show("drop", lambda: con.execute("drop table if exists u").fetchone())
# a `__del__` that raises, and one in each class
class Bad(mmap.mmap):
    def __del__(self): print("bad"); self.close(); print(self.closed)
b = Bad(-1, 5); del b
class T2(tuple):
    def __len__(self): return 100
print(T2((1, 2)).__sizeof__(), sys.getsizeof(T2()) == sys.getsizeof(T2((1,))) - 8)
def f[T, **P, *Q](a): pass
class K[T]: pass
type A[T] = T
for t in *f.__type_params__, *K.__type_params__, *A.__type_params__, typing.TypeVar("T"): show("param", lambda: (t.__module__, repr(t)))
show("param", lambda: delattr(f.__type_params__[0], "__module__")); show("param", lambda: list[f.__type_params__[0]])
