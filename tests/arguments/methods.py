# every special method of every type of the modules in C, called with 0..4 plain objects, and with a keyword
import sys, os, io, importlib, types, gc
MODS = """builtins _abc _ast _asyncio _bisect _bz2 _codecs _collections _contextvars _csv _ctypes _datetime _decimal _elementtree _functools _hashlib _blake2 _md5 _sha1 _sha2 _sha3
_io _json _lsprof _lzma _multiprocessing _operator _pickle _queue _random _socket _sqlite3 _sre _ssl _struct _thread _tokenize _typing _weakref _weakrefset _zoneinfo array itertools
mmap posix pyexpat select time types unicodedata zlib operator collections weakref datetime decimal functools re sys _curses_panel _uuid resource""".split()
mode = sys.argv[1] if len(sys.argv) > 1 else "special"
seen = {}
def add(t):
    if isinstance(t, type) and not (t.__flags__ & 512 and (any(type(v).__name__ == "function" for v in vars(t).values()) or type(t) is not type)) and t.__module__ not in ("__main__",) and t not in seen: seen[t] = t.__module__ + "." + t.__qualname__
mods = []
for m in MODS:
    try: mods.append(importlib.import_module(m))
    except ImportError: pass
for m in mods:
    for v in list(vars(m).values()): add(v)
for t in list(seen):
    for v in list(vars(t).values()): add(v); add(type(v))
import array, collections, datetime, decimal, itertools, functools, re, weakref, _thread, _struct, contextvars, _random, operator, zlib, bz2, lzma, hashlib, pickle, _csv, sqlite3, select, mmap, _queue, _ssl, socket, ctypes, _asyncio, asyncio, zoneinfo, _json, json, xml.etree.ElementTree as ET, pyexpat
def g(): yield
async def co(): pass
async def ag(): yield
class C: pass
c = C(); loop = asyncio.new_event_loop()
co_ = co()
class P(ctypes.Structure): _fields_ = [("a", ctypes.c_int)]
insts = [1, True, 1.5, 1j, "a", b"a", bytearray(b"a"), (1,), [1], {1: 2}, {1}, frozenset({1}), None, ..., NotImplemented, range(3), slice(1), memoryview(b"ab"),
 iter([]), iter(()), iter(""), iter("\xe9"), iter(b""), iter(bytearray()), iter({}), iter({}.values()), iter({}.items()), reversed({}), reversed({}.values()), reversed({}.items()), iter(set()), iter(range(2)), iter(range(10**30)), iter(int, 1), reversed([]), reversed(()), {}.keys(), {}.values(), {}.items(), iter(memoryview(b"")),
 enumerate([]), zip(), map(len, []), filter(None, []), g(), co_, ag(), ag().__anext__(), ag().asend(None), ag().athrow(ValueError), property(), classmethod(len), staticmethod(len), super(C, c), object(), ValueError(), OSError(), SystemExit(), StopIteration(), UnicodeDecodeError("a", b"", 0, 0, ""), KeyError(), ImportError(), SyntaxError(), NameError(), AttributeError(), ExceptionGroup("a", [ValueError()]),
 g, len, c.__init__, C.__dict__["__dict__"], int.__add__, (1).__add__, str.join, "a".join, dict.__dict__["fromkeys"], type.__dict__["__dict__"], slice.start, C.__dict__, sys._getframe(), g.__code__, (lambda: c).__closure__, sys, types.SimpleNamespace(), list[int], int | str, types.CellType(1), types.MethodType(g, 1), g.__code__.co_lines(), g.__code__.co_positions(), sys.flags, sys.version_info, sys.implementation,
 array.array("i"), iter(array.array("i")), collections.deque(), iter(collections.deque()), reversed(collections.deque()), collections.defaultdict(), collections.OrderedDict(), iter(collections.OrderedDict()), collections.OrderedDict().keys(), collections.OrderedDict().values(), collections.OrderedDict().items(), reversed(collections.OrderedDict()), collections.namedtuple("n", "a").a, collections.Counter(),
 datetime.date(1, 1, 2), datetime.datetime(1, 1, 2), datetime.time(), datetime.timedelta(1), datetime.timezone.utc, datetime.tzinfo(), datetime.date(1, 1, 1).isocalendar(), decimal.Decimal(1), decimal.Context(), decimal.localcontext(), decimal.Context().flags,
 functools.partial(len), functools.lru_cache(g), functools.lru_cache(maxsize=0)(g), functools.lru_cache(None)(g), functools.cmp_to_key(g), functools.cmp_to_key(g)(1), functools.reduce, re.compile("a"), re.match("a", "a"), re.compile("a").scanner("a"), re.compile("a").finditer(""),
 weakref.ref(c), weakref.proxy(c), weakref.proxy(C), weakref.proxy(g), _thread.allocate_lock(), _thread.RLock(), _thread._local(), _struct.Struct("i"), _struct.Struct("i").iter_unpack(b""), contextvars.ContextVar("a"), contextvars.ContextVar("b").set(1), contextvars.Context(), iter(contextvars.Context()), contextvars.Context().keys(), contextvars.Context().values(), contextvars.Context().items(), _random.Random(), operator.itemgetter(1), operator.attrgetter("a"), operator.methodcaller("a"),
 zlib.compressobj(), zlib.decompressobj(), bz2.BZ2Compressor(), bz2.BZ2Decompressor(), lzma.LZMACompressor(), lzma.LZMADecompressor(), hashlib.md5(), hashlib.sha3_256(), hashlib.shake_128(), hashlib.blake2b(), hashlib.blake2s(), __import__("_md5").md5(), __import__("_sha1").sha1(), __import__("_sha2").sha256(), __import__("_sha2").sha512(), __import__("hmac").HMAC(b"a", None, "md5"),
 io.StringIO(), io.BytesIO(), io.FileIO(os.devnull), open(os.devnull, "rb"), open(os.devnull, "wb"), open(os.devnull, "r+b"), open(os.devnull), io.BytesIO().getbuffer(), io.IncrementalNewlineDecoder(None, True), io.BufferedRWPair(io.BytesIO(), io.BytesIO()),
 pickle.Pickler(io.BytesIO()), pickle.Unpickler(io.BytesIO()), pickle.Pickler(io.BytesIO()).memo, pickle.PickleBuffer(b""), _csv.reader([]), _csv.writer(io.StringIO()), _csv.reader([]).dialect, sqlite3.connect(":memory:"), sqlite3.connect(":memory:").cursor(), sqlite3.Row(sqlite3.connect(":memory:").cursor(), (1,)), select.poll(), select.epoll(), mmap.mmap(-1, 10), _queue.SimpleQueue(), socket.socket(), _ssl._SSLContext(_ssl.PROTOCOL_TLS_CLIENT), _ssl.MemoryBIO(),
 ctypes.c_int(1), ctypes.c_char_p(b""), ctypes.c_void_p(), (ctypes.c_int * 2)(), P(), P.a, ctypes.pointer(ctypes.c_int()), ctypes.CFUNCTYPE(None)(), ctypes.byref(ctypes.c_int()), ctypes.CDLL(None).abs, _asyncio.Future(loop=loop), zoneinfo.ZoneInfo("UTC"), _json.make_encoder, _json.make_scanner(json.JSONDecoder()), ET.Element("a"), ET.TreeBuilder(), ET.XMLParser(), iter(ET.Element("a").iter()), pyexpat.ParserCreate(), _csv.Dialect(),
 os.scandir("/"), next(os.scandir("/")), os.stat("/"), __import__("time").localtime(0), __import__("unicodedata").ucd_3_2_0,
 itertools.chain(), itertools.count(), itertools.cycle([]), itertools.repeat(1), itertools.accumulate([]), itertools.batched([], 1), itertools.combinations([], 1), itertools.combinations_with_replacement([], 1), itertools.compress([], []), itertools.dropwhile(None, []), itertools.filterfalse(None, []), itertools.groupby([]), itertools.islice([], 1), itertools.pairwise([]), itertools.permutations([]), itertools.product(), itertools.starmap(None, []), itertools.takewhile(None, []), itertools.zip_longest(), itertools.tee([])[0],
 __import__("typing").TypeVar("T"), __import__("typing").ParamSpec("P"), __import__("typing").TypeVarTuple("Ts"), __import__("typing").ParamSpec("P").args, __import__("typing").ParamSpec("P").kwargs, __import__("typing").Generic]
exec("type X = int\ninsts.append(X)")
inst = {}
for i in insts:
    add(type(i)); inst.setdefault(type(i), i)
def find(t):
    if t in inst: return inst[t]
    if t is type: return C
    for u in inst:
        if issubclass(u, t): return inst[u]
SKIP = {"__del__", "__init_subclass__", "__subclasses__", "acquire", "lock", "get", "wait", "accept", "exit", "__enter__", "raise_signal", "input", "poll", "do_handshake", "__exit__", "acquire_lock", "breakpoint"}
if mode == "special": SKIP -= {"__exit__", "__enter__"}
import re as R
def show(e): return R.sub("0x[0-9a-f]+", "0x", f"{type(e).__name__}: {e}")[:150]
def call(f, *a, **k):
    try: r = f(*a, **k)
    except TypeError as e:
        m = show(e)
        return m
    except BaseException as e: return "other " + type(e).__name__
    return "ok"
sys.stdout.reconfigure(line_buffering=False)
o = object()
for t, name in sorted(seen.items(), key=lambda p: p[1]):
    if name == "_ctypes.CFuncPtr": continue
    for n, v in sorted(vars(t).items()):
        sp = n.startswith("__") and n.endswith("__")
        if n in SKIP or n == "__enter__" and "lock" in name.lower() or sp != (mode == "special") or type(v).__name__ not in ("wrapper_descriptor", "method_descriptor", "classmethod_descriptor", "staticmethod", "builtin_function_or_method"): continue
        k = type(v).__name__
        if k in ("wrapper_descriptor", "method_descriptor"):
            s = find(t)
            if s is None:
                print(name, n, "NO INSTANCE"); continue
            f = functools.partial(v, s)
            print(name, n, "[] unbound ->", call(v)); print(name, n, "[] wrong ->", call(v, C()) if t is not object else "")
        elif k == "classmethod_descriptor": f = getattr(t, n)
        else: f = getattr(t, n)
        if n == "__new__": f = functools.partial(f, t)
        if n == "__setattr__" and t is type: continue
        for a in range(5):
            if mode != "special" and a == 0 and not sp: pass
            print(name, n, a, "->", call(f, *[o] * a))
        print(name, n, "kw ->", call(f, zz=1))
sys.stdout.flush(); os._exit(0)
