import functools, itertools, operator, json, re, string, copy, textwrap, random, enum, dataclasses, typing, io, sys, os, time, datetime, bisect, heapq, statistics, contextlib, abc
print(functools.reduce(operator.add, [1, 2, 3]), functools.partial(pow, 2)(5), functools.partial(int, base=2)("101"))
@functools.lru_cache(maxsize=None)
def fib(n): return n if n < 2 else fib(n - 1) + fib(n - 2)
print(fib(60), fib.cache_info().misses)
@functools.wraps(fib)
def w(): pass
print(w.__name__)
print(list(itertools.chain([1], [2])), list(itertools.product("ab", [1, 2])), list(itertools.permutations([1, 2, 3], 2))[:3], list(itertools.combinations("abc", 2)), list(itertools.accumulate([1, 2, 3])), list(itertools.zip_longest([1], [2, 3], fillvalue=0)), [(k, list(g)) for k, g in itertools.groupby("aab")], list(itertools.repeat(1, 2)), list(itertools.starmap(pow, [(2, 3)])), list(itertools.dropwhile(lambda x: x < 2, [1, 2, 1])), list(itertools.pairwise([1, 2, 3])), list(itertools.batched("abcde", 2)), list(itertools.islice(itertools.cycle([1, 2]), 5)), list(itertools.compress("abc", [1, 0, 1])), next(itertools.count(5, 2)))
print(json.dumps({"a": [1, 2.5, None, True, "é\n"], "b": {}}), json.dumps([1, {"z": 1, "a": 2}], indent=2, sort_keys=True), json.loads('{"x": [1, -2.5e3, "\\u0041", null, false]}'), json.dumps({"a": 1}, separators=(",", ":")))
try: json.loads("{bad")
except json.JSONDecodeError as e: print("json", e)
m = re.match(r"(\w+)@(?P<dom>\w+)\.com", "joe@site.com"); print(m.group(0), m.group(1), m["dom"], m.groups(), m.span())
print(re.findall(r"\d+", "a1b22"), re.sub(r"(\d)", r"<\1>", "a1b2"), re.split(r"[,;]\s*", "a, b;c"), re.search("z", "abc"), re.sub("a", lambda m: m.group().upper(), "banana"), bool(re.fullmatch("a+?b*", "aabb")), [m.start() for m in re.finditer("a", "banana")], re.compile("X", re.I).findall("xX"))
print(string.ascii_lowercase, string.digits, operator.itemgetter(1)([1, 2]), operator.attrgetter("real")(5), textwrap.dedent("  a\n  b"))
x = [1, [2]]; y = copy.deepcopy(x); y[1].append(3); print(x, y)
class Color(enum.Enum):
    RED = 1
    GREEN = enum.auto()
    @property
    def low(self): return self.name.lower()
print(Color.RED, repr(Color.GREEN), Color.RED.value, Color(2).name, Color["RED"].low, list(Color), Color.RED is Color(1), Color.RED == 1, len(Color))
class I(enum.IntEnum): A = 1; B = 2
print(I.A + 1, I.B > I.A, I.A == 1)
@dataclasses.dataclass(order=True)
class DC:
    a: int
    b: str = "x"
    c: list = dataclasses.field(default_factory=list, compare=False)
    def __post_init__(self): self.a += 1
d = DC(1); print(d, d == DC(1), DC(1) < DC(2), dataclasses.asdict(d), dataclasses.replace(d, b="q"), [f.name for f in dataclasses.fields(d)])
@dataclasses.dataclass(frozen=True)
class F: x: int = 0
try: F().x = 1
except dataclasses.FrozenInstanceError as e: print(e)
print(hash(F(1)) == hash(F(1)), {F(1): 2}[F(1)])
b = io.StringIO(); print("hey", file=b); b.write("x"); print(repr(b.getvalue()))
print(datetime.date(2024, 2, 28) + datetime.timedelta(days=2), datetime.datetime(2024, 1, 2, 3, 4).isoformat(), datetime.datetime(2024, 1, 2).strftime("%Y/%m/%d"), (datetime.date(2024, 3, 1) - datetime.date(2024, 2, 1)).days)
h = [3, 1, 2]; heapq.heapify(h); heapq.heappush(h, 0); print(heapq.heappop(h), heapq.heappop(h), heapq.nlargest(2, [1, 3, 2]), bisect.bisect([1, 2, 2, 3], 2))
print(statistics.mean([1, 2, 3]), statistics.median([1, 3, 2]))
@contextlib.contextmanager
def cm(x):
    print("in"); 
    try: yield x
    finally: print("out")
with cm(5) as v: print(v)
with contextlib.suppress(KeyError): {}["a"]
class AB(abc.ABC):
    @abc.abstractmethod
    def f(self): ...
try: AB()
except TypeError as e: print(e)
r = random.Random(1); v = [r.random() for _ in range(3)]; print(all(0 <= q < 1 for q in v), random.choice([5]))
class NT(typing.NamedTuple):
    x: int
    y: int = 2
print(NT(1), NT(1).y, sys.version_info >= (3, 12), os.path.join("a", "b"), os.path.basename("a/b.c"))
@functools.singledispatch
def sd(x): return "obj"
@sd.register
def _(x: int): return "int"
print(sd(1), sd("a"))
class CP:
    @functools.cached_property
    def z(self): print("compute"); return 1
c = CP(); print(c.z, c.z)
@functools.total_ordering
class TO:
    def __init__(s, v): s.v = v
    def __eq__(s, o): return s.v == o.v
    def __lt__(s, o): return s.v < o.v
print(TO(1) >= TO(0))
import tempfile
with tempfile.TemporaryDirectory() as td:
    fn = os.path.join(td, "f.txt")
    with open(fn, "w") as f: f.write("l1\nl2\n")
    with open(fn) as f: print([l.strip() for l in f], os.path.exists(fn))
    print(open(fn).read().split())
