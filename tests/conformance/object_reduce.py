# Instances of subclasses of the classes written in C, copied and pickled by `object.__reduce__`: refused when the instance holds more than attributes
# and slots, as CPython sees by its size. `dateutil.tz.tzlocal` is such a subclass of `tzinfo`.
import array, collections, copy, datetime, decimal, functools, io, itertools, operator, pickle, random, re, struct, threading, types, weakref, zlib
def go(f):
    try: return f()
    except Exception as e: return "refused" if str(e) == "cannot pickle 'X' object" else f"{type(e).__name__}: {e}"
def show(x): return x if type(x) is str else re.sub("0x[0-9a-f]+", "0x", repr(x))[:110]
MADE = [(datetime.tzinfo, ()), (datetime.date, (2020, 1, 2)), (datetime.datetime, (2020, 1, 2)), (datetime.time, (1, 2)), (datetime.timedelta, (3,)), (types.SimpleNamespace, ()),
    (types.ModuleType, ("m",)), (list, ([1, 2],)), (dict, ({1: 2},)), (set, ([1],)), (frozenset, ([1],)), (tuple, ([1, 2],)), (int, (5,)), (float, (1.5,)), (complex, (1, 2)), (str, ("a",)),
    (bytes, (b"a",)), (bytearray, (b"a",)), (enumerate, ("ab",)), (zip, ("ab",)), (map, (len, "ab")), (filter, (None, "ab")), (reversed, ("ab",)), (property, ()), (Exception, ("a",)),
    (OSError, (1, "a")), (collections.deque, ([1],)), (collections.OrderedDict, ()), (collections.defaultdict, (int,)), (array.array, ("i", [1])), (decimal.Decimal, ("1.5",)),
    (functools.partial, (print, 1)), (io.BytesIO, (b"a",)), (io.StringIO, ("a",)), (itertools.count, (1,)), (itertools.chain, ("a",)), (random.Random, (1,)), (threading.local, ()),
    (weakref.ref, (go,)), (types.GenericAlias, (list, (int,))), (object, ())]
class Slots:
    __slots__ = ("p", "q")
    __reduce__ = object.__reduce__
MADE.append((Slots, ()))
for base, args in MADE:
    for i, ns in enumerate(({}, {"__slots__": ()}, {"__slots__": ("sl",)})):
        try: X = type("X", (base,), {"__reduce__": object.__reduce__} | ns)
        except TypeError as e: print(base.__name__, i, "no class:", e); continue
        globals()["X"] = X; X.__module__ = __name__
        x = X(*args)
        if i == 0 and base is not weakref.ref: go(lambda: setattr(x, "attr", 3))
        if i == 2: x.sl = 4
        print(base.__name__, i, "|", show(go(lambda: x.__reduce_ex__(4)[2:3])), "|", show(go(lambda: x.__reduce_ex__(2)[1])), "|", type(go(lambda: copy.copy(x))).__name__, end=" | ")
        y = go(lambda: pickle.loads(pickle.dumps(x)))
        print(type(y).__name__ if type(y) is not str else show(y), getattr(y, "attr", None), getattr(y, "sl", None))
class TZ(datetime.tzinfo):
    __reduce__ = object.__reduce__
    def __init__(self): self.name = "here"
    def utcoffset(self, dt): return datetime.timedelta(hours=2)
    def tzname(self, dt): return self.name
d = datetime.datetime(2020, 1, 2, tzinfo=TZ())
for e in copy.deepcopy(d), pickle.loads(pickle.dumps(d)): print(e, e.tzname(), e == d, e.tzinfo is d.tzinfo)
