# What a list, a deque, an array... holds is read after the arguments are converted, and again after each comparison: the `__index__` of an
# argument, the `__eq__` or the `__repr__` of an item may change it.
import heapq
import itertools
import json
import math
import xml.etree.ElementTree as ET
from array import array
from collections import OrderedDict, deque


def r(f, *a):
    try:
        return f(*a)
    except Exception as e:
        return f"{type(e).__name__}: {e}"


class Index:
    def __init__(self, n, f):
        self.n, self.f = n, f

    def __index__(self):
        self.f()
        return self.n


class E:
    f = None

    def __init__(self, n):
        self.n = n

    def __eq__(self, o):
        for x in self, o:
            if isinstance(x, E):
                f, x.f = x.f, None
                if f:
                    f()
        return isinstance(o, E) and self.n == o.n

    __hash__ = None

    def __repr__(self):
        return f"E{self.n}"


# indices
calls = {
    "x[5]": lambda x, i, v: x[i(5)],
    "x[-1]": lambda x, i, v: x[i(-1)],
    "x[1:]": lambda x, i, v: x[i(1):],
    "x[:-1]": lambda x, i, v: x[:i(-1)],
    "x[::-2]": lambda x, i, v: x[::i(-2)],
    "x[5] = v": lambda x, i, v: x.__setitem__(i(5), v[0]),
    "x[-1] = v": lambda x, i, v: x.__setitem__(i(-1), v[0]),
    "x[1:-1] = v": lambda x, i, v: x.__setitem__(slice(1, i(-1)), v),
    "x[::2] = v": lambda x, i, v: x.__setitem__(slice(None, None, i(2)), v),
    "del x[5]": lambda x, i, v: x.__delitem__(i(5)),
    "del x[-1]": lambda x, i, v: x.__delitem__(i(-1)),
    "del x[1:-1]": lambda x, i, v: x.__delitem__(slice(1, i(-1))),
    "del x[::-2]": lambda x, i, v: x.__delitem__(slice(None, None, i(-2))),
    "insert": lambda x, i, v: x.insert(i(4), v[0]),
    "insert -1": lambda x, i, v: x.insert(i(-1), v[0]),
    "pop": lambda x, i, v: x.pop(i(3)),
    "pop -1": lambda x, i, v: x.pop(i(-1)),
    "index": lambda x, i, v: x.index(x[1], i(-4)),
    "index 0": lambda x, i, v: x.index(x[1], 0, i(-1)),
    "rotate": lambda x, i, v: x.rotate(i(1)),
    "x *= 2": lambda x, i, v: x.__imul__(i(2)),
}
tree = "<r><a/><b/><c/><d/><e/><f/></r>"
kinds = {
    "list": (lambda: [0, 1, 2, 3, 4, 5], [7, 8]),
    "bytearray": (lambda: bytearray(range(6)), b"\7\x08"),
    "array": (lambda: array("i", range(6)), array("i", [7, 8])),
    "deque": (lambda: deque(range(6)), [7, 8]),
    "Element": (lambda: ET.fromstring(tree), [ET.Element("y"), ET.Element("z")]),
}


def cut(x):
    if isinstance(x, deque):
        while len(x) > 2:
            x.pop()
    else:
        del x[2:]


def grow(x):
    if isinstance(x, array):
        x.extend([1, 1, 1])
    else:
        x.extend([ET.Element("n")] * 3 if isinstance(x, ET.Element) else [1, 1, 1])


def show(x):
    if isinstance(x, ET.Element):
        return x.tag + ":" + "".join(c.tag for c in x)
    if type(x) is list:
        return [show(y) for y in x]
    return x


for kind, (new, v) in kinds.items():
    for hook in cut, grow:
        for name, call in calls.items():
            # these of CPython look at memory that was given back, or that is not the bytearray's
            if kind == "bytearray" and (name.startswith("index") or "= v" in name or "del" in name) or not hasattr(new(), name.split()[0]) and name[0] != "x" and name[:4] != "del ":
                continue
            if kind == "deque" and ":" in name or name.startswith("x *=") and kind in ("Element", "array"):
                continue
            x = new()
            y = r(call, x, lambda n: Index(n, lambda: hook(x)), v)
            print(kind, name, hook.__name__, show(y), show(x), sep="; ")

# methods of bytearray that have a number among their arguments
for name, call in {
    "split": lambda b, i: b.split(b",", i(1)),
    "rsplit": lambda b, i: b.rsplit(b",", i(1)),
    "split None": lambda b, i: b.split(None, i(1)),
    "replace": lambda b, i: b.replace(b",", b"-", i(1)),
    "ljust": lambda b, i: b.ljust(i(9), b"."),
    "rjust": lambda b, i: b.rjust(i(9), b"."),
    "center": lambda b, i: b.center(i(9), b"."),
    "zfill": lambda b, i: b.zfill(i(9)),
    "expandtabs": lambda b, i: b.expandtabs(i(3)),
    "hex": lambda b, i: b.hex(":", i(2)),
    "splitlines": lambda b, i: b.splitlines(i(1)),
}.items():
    for change in lambda b: b.clear(), lambda b: b.extend(b"\t,z"):
        b = bytearray(b"a, b,c")
        print(name, r(call, b, lambda n: Index(n, lambda: change(b))), b, sep="; ")
m = memoryview(b"abc")
print(r(m.hex, ":", Index(1, m.release)))

# items that are compared
hooks = {
    "append": lambda x: x.append(9),
    "clear": lambda x: x.clear(),
    "pop": lambda x: x.pop(),
    "replace": lambda x: x.__setitem__(-1, 9),
}
for new in list, deque:
    for hook, h in hooks.items():
        for name, call in {
            "in": lambda x: 9 in x,
            "not in": lambda x: 9 not in x,
            "count": lambda x: x.count(9),
            "count E": lambda x: x.count(E(1)),
            "index": lambda x: x.index(9),
            "remove": lambda x: x.remove(9),
            "==": lambda x: x == new([0, E(1), 2, 9]),
            "<": lambda x: x < new([0, E(1), 2, 9]),
            "== longer": lambda x: x == new([0, E(1), 2, 9, 9]),
        }.items():
            x = new([0, E(1), 2, 3])
            x[1].f = lambda: h(x)
            print(new.__name__, name, hook, r(call, x), x, sep="; ")
print((E(1), 2, E(3)).count(E(3)), E(3) in (1, E(3)), [1, 2, 1, 1.0, True, "1"].count(1), float("nan") in [float("nan")])
nan = float("nan")
print([nan, 1, nan].count(nan), [nan].index(nan), nan in [1, nan], nan in (1, nan))

# number of conversions
a = array("i")
n = []
one = Index(1, lambda: n.append(1))
for f in (lambda: a.append(one), lambda: a.insert(0, one), lambda: a.extend([one, one]), lambda: a.extend((one,)), lambda: a.fromlist([one]),
          lambda: a.__setitem__(0, one), lambda: array("i", [one]), lambda: array("i", iter([one]))):
    n.clear()
    print(r(f), len(n), a)
a = array("i", [1, 2])
m = memoryview(a)
for f in (lambda: a.fromlist([]), lambda: a.fromlist([1]), lambda: a.__delitem__(9), lambda: a.__delitem__(0), lambda: a.__delitem__(slice(1, 1)),
          lambda: a.__setitem__(slice(0, 1), array("i", [5])), lambda: a.__setitem__(slice(0, 1), array("i"))):
    print(r(f), a)
m.release()

# `list.__init__` empties the list first
x = [1, 2, 3]
x.__init__(x)
print(x)
x = [1, 2]
x.__init__(len(x) for _ in range(3))
print(x)
x = [1, 2]
print(r(x.__init__, 5), x)
x.__init__(x + [4])
print(x)

# a list looks empty while it is sorted
for name, f in {"clear": lambda: x.clear(), "sort": lambda: x.sort(), "append": lambda: x.append(1), "len": lambda: seen.append(len(x)),
                "reverse": lambda: x.reverse(), "del": lambda: x.__delitem__(slice(None))}.items():
    x = [3, 1, 2]
    seen = []
    print(name, r(lambda: x.sort(key=lambda v: (f(), v)[1])), x, seen)


# a deque that is changed by its own methods
d = deque([1, 2, 3])
d.extend(d)
print(d)
d.extendleft(d)
print(d)
d += d
print(len(d), r(lambda: d + d == d * 2))
d = deque([1, 2, 3], maxlen=True)
print(d, d.maxlen, r(deque, [], 1 << 70), r(deque, [], -1), r(deque, [], "1"))
d = deque(range(5), 5)
print(r(d.insert, 1, 9), r(lambda: d[1 << 70]))


# iterators that come back to the function that asks them for an item
class Again:
    def __init__(self, items, at):
        self.it, self.at, self.n = iter(items), at, 0

    def __iter__(self):
        return self

    def __next__(self):
        self.n += 1
        if self.n in self.at:
            got.append(next(i, "end"))
        return next(self.it)


count = 0
for at in (1,), (2,), (3,), (2, 4), (7,), (6, 7):
    for name, f in {
        "accumulate": itertools.accumulate,
        "accumulate max": lambda x: itertools.accumulate(x, max),
        "accumulate initial": lambda x: itertools.accumulate(x, initial=5),
        "islice": lambda x: itertools.islice(x, 5),
        "islice 1, 6, 2": lambda x: itertools.islice(x, 1, 6, 2),
        "islice 4, None": lambda x: itertools.islice(x, 4, None),
        "cycle": lambda x: itertools.islice(itertools.cycle(x), 15),
        "pairwise": itertools.pairwise,
        "takewhile": lambda x: itertools.takewhile(lambda v: v < 8, x),
        "dropwhile": lambda x: itertools.dropwhile(lambda v: v < 3, x),
        "compress": lambda x: itertools.compress(x, [1, 0, 1, 1, 0, 1]),
        "groupby": lambda x: (k for k, g in itertools.groupby(x)),
        "chain": lambda x: itertools.chain([0], x, [9]),
        # CPython goes on for ever when it comes back at the end of the longest
        "zip_longest": lambda x: itertools.zip_longest([1, 2], x, "abcd" if 7 not in at else "abcdefgh", fillvalue="-"),
    }.items():
        got = []
        i = f(Again([4, 2, 8, 1, 1, 3], at))
        if isinstance(i, (itertools.islice, itertools.accumulate, itertools.pairwise, itertools.takewhile, itertools.dropwhile, itertools.compress,
                          itertools.chain, itertools.zip_longest)):
            print(name, at, r(list, i), got)


# groups: a key is forgotten once its item is given
class Key:
    def __init__(self, v):
        self.v = v

    def __eq__(self, o):
        n.append((self.v, o.v))
        return self.v == o.v


n = []
print([len(list(g)) for k, g in itertools.groupby([1, 1, 2, 2, 2, 3], Key)], n)
n = []
print([k.v for k, g in itertools.groupby([1, 1, 2, 2, 2, 3], Key)], n)
n = []
print([next(g) for k, g in itertools.groupby([1, 1, 2, 2, 2, 3], Key)], n)


# heaps: what is written is what stands there after the comparison
class V:
    f = None

    def __init__(self, n):
        self.n = n

    def __lt__(self, o):
        for x in self, o:
            f, x.f = x.f, None
            if f:
                f()
        return self.n < o.n


def swap():
    h[0], h[-1] = V(100), V(-5)


for name, call in {
    "heappush": lambda: heapq.heappush(h, x),
    "heappop": lambda: heapq.heappop(h).n,
    "heapreplace": lambda: heapq.heapreplace(h, x).n,
    "heappushpop": lambda: heapq.heappushpop(h, x).n,
    "heapify": lambda: heapq.heapify(h),
}.items():
    for change in swap, lambda: h.append(V(4)), lambda: h.clear():
        for at in 0, 1, 2, 4:
            h = [V(k) for k in (3, 5, 7, 9, 8)]
            x = V(6)
            h[at].f = change
            print(name, at, r(call), [v.n for v in h])


# dicts
class B:
    def __bool__(self):
        o["c"] = 3
        return True


o = OrderedDict(a=1, b=2)
print(o.popitem(last=B()), o)


class R:
    def __init__(self, f):
        self.f = f

    def __repr__(self):
        self.f()
        return "R"


for f in (lambda: d.update(b=5), lambda: d.update(c=3), lambda: d.pop("b", 0), lambda: d.clear(), lambda: d.update(a=0)):
    d = {"a": R(f), "b": 1}
    print(repr(d), len(d))
    d = {"a": R(f), "b": 1}
    print(json.dumps(d, default=lambda x: repr(x)), len(d))
    d = {"a": R(f), "b": 1}
    print(json.dumps(d, default=lambda x: repr(x), sort_keys=True), len(d))


# others
class Float:
    def __float__(self):
        x.clear()
        return 1.5


x = [Float(), 2, 3]
print(math.fsum(x), x)
for new in bytes, bytearray:
    b = new(b"abc")
    print(Index(97, int) in b, Index(1, int) in b, r(lambda: Index(256, int) in b), r(lambda: Index(-1, int) in b), r(lambda: "a" in b),
          r(lambda: 1.5 in b), r(lambda: Index("x", int) in b), b"bc" in b, memoryview(b"ab") in b, True in b, 1 << 70 in [1], r(lambda: 1 << 70 in b))
