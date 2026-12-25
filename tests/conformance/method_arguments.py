# methods of built-in types called with too few or too many arguments, or with a keyword: each counts them before it reads one
import warnings; warnings.simplefilter("ignore")
import array, collections, contextvars, datetime, decimal, functools, io, itertools, operator, re, struct, sys, types, weakref


class C: pass
D = decimal.Decimal
c = C()
def g(): yield
objects = [1, True, 1.5, 1j, "a", b"a", bytearray(b"a"), (1,), [1], {1: 2}, {1}, frozenset({1}), None, ..., NotImplemented, range(3), slice(1), memoryview(b"ab"),
    iter([]), iter(()), iter(b""), iter({}), iter({}.values()), reversed([]), iter(set()), iter(range(2)), iter(int, 1), {}.keys(), {}.values(), {}.items(),
    enumerate([]), zip(), map(len, []), filter(None, []), g(), property(), classmethod(len), staticmethod(len), object(), KeyError(), OSError(), ImportError(), SyntaxError(),
    UnicodeDecodeError("a", b"", 0, 0, ""), ExceptionGroup("a", [ValueError()]), g, c.__init__, int.__add__, (1).__add__, str.join, slice.start, C.__dict__, sys._getframe(),
    g.__code__, types.SimpleNamespace(), list[int], int | str, types.CellType(1), types.MethodType(g, 1),
    datetime.date(1, 1, 2), datetime.datetime(1, 1, 2), datetime.time(), datetime.timedelta(1), datetime.timezone.utc, decimal.Decimal(1), decimal.Context(),
    collections.deque(), collections.OrderedDict(), collections.defaultdict(), functools.partial(len), functools.cmp_to_key(g)(1), re.compile("a"), re.match("a", "a"),
    itertools.count(), itertools.chain(), itertools.repeat(1), array.array("i"), struct.Struct("i"), contextvars.ContextVar("a"), io.StringIO(), io.BytesIO(),
    operator.itemgetter(1), weakref.ref(c)]
SLOTS = [f"__{n}__" for n in sorted("""repr str hash iter next len neg pos abs invert int float index await aiter anext setattr setitem set lt le eq ne gt ge getattribute delattr getitem
    delitem delete divmod rdivmod add radd sub rsub mul rmul imul iadd isub mod rmod truediv rtruediv floordiv rfloordiv lshift rshift and rand or ror ior xor rxor
    buffer release_buffer reversed length_hint complex trunc floor ceil bytes""".split())]


def said(f, *a, **k):
    try: f(*a, **k)
    except TypeError as e: return str(e)
    except Exception: pass
    return "no TypeError"


for o in objects:
    t, found = type(o), {}
    for n in SLOTS:
        # inherited or not: `vars` of a class is another subject
        f = next((vars(b)[n] for b in t.__mro__ if n in vars(b)), None)
        if type(f).__name__ not in ("wrapper_descriptor", "method_descriptor"): continue
        f = functools.partial(f, o)
        lines = tuple(said(f, *[None] * k).replace(n, "NAME") for k in (0, 1, 2, 3, 4)
                      if "argument" in said(f, *[None] * k))
        found.setdefault(lines + (said(f, zz=1).replace(n, "NAME"),), []).append(n[2:-2])
    print(t.__name__)
    for lines, names in found.items(): print("  ", *names, "|", " / ".join(lines))

for n, os in ("__contains__", ([], (), "", b"", {}, set(), {}.keys(), collections.deque())), ("__bool__", (1, 1.5, None, D(1))), ("__get__", (g, property(), str.join, classmethod(len))):
    for o in os: print(n, type(o).__name__, *[said(vars(type(o))[n], o, *[None] * k) for k in (0, 3)], sep=" / ")
print("class methods")
for t in list, dict, collections.deque, array.array, re.Pattern, itertools.chain, contextvars.ContextVar, functools.partial, types.MappingProxyType:
    print(t.__name__, *[said(t.__class_getitem__, *[1] * k) for k in range(4)], said(t.__class_getitem__, zz=1), sep=" / ")
print("other methods")
e, x, p = KeyError(), ExceptionGroup("a", [ValueError()]), property()
for f in (e.with_traceback, e.add_note, x.derive, x.split, x.subgroup, g.__code__.co_lines, g.__code__.co_positions, g.__code__._varname_from_oparg, sys._getframe().clear,
          memoryview._from_flags, p.getter, p.setter, p.deleter, C.mro, [].index, ().index, "".index, decimal.Context().to_sci_string, decimal.Context().clear_flags):
    print(f.__qualname__)
    if f.__name__ != "_from_flags": f = functools.partial(getattr(type(f.__self__), f.__name__), f.__self__)
    for k in 0, 1, 2, 3, 4:
        s = said(f, *[None] * k)
        if "argument" in s: print("  ", k, s)
    print("  ", said(f, zz=1))

print("names")
class L(list): pass
class Di(dict): pass
print(*[f.__qualname__ for f in (L().append, L.append, dict.fromkeys, L().__add__, len, e.add_note, L.mro, Di.fromkeys, Di().fromkeys, int.from_bytes, True.from_bytes,
    bool.from_bytes, type.__call__, L.__call__, object.__new__, str.maketrans, Di.__new__, Di.__init_subclass__, D(1).sqrt, D.from_float)])
print("before self")
for f in (int.__add__, D.__add__, D.__hash__, str.join, list.append, BaseException.with_traceback, type.mro, dict.fromkeys, itertools.chain.__dict__["__class_getitem__"]):
    print(said(f), "/", said(f, c))
# operators and functions still find them
print(D(1) + 2, 3 - D(1), -D(1), hash(D(1)), D(2) ** 3, pow(D(2), 3, 5), divmod(D(7), 2), D(7).__rpow__(2), D(1).__eq__("a"), D(1).__add__("a"))
