# {**x}, |=, update, f(**x) and the mapping patterns of match: which keys are hashed and compared, and what other mappings are asked
import collections
import types

log = []


class K:
    def __init__(self, n, side=""):
        self.n, self.side = n, side

    def __hash__(self):
        log.append(f"h{self.n}{self.side}")
        return hash(self.n)

    def __eq__(self, other):
        log.append(f"{self.n}{self.side}={getattr(other, 'n', other)}{getattr(other, 'side', '')}")
        return self.n == getattr(other, "n", other)

    def __repr__(self):
        return f"K{self.n}{self.side}"


class Sub(dict):
    pass


class Own(dict):
    def __iter__(self):
        log.append("iter")
        return super().__iter__()

    def keys(self):
        log.append("keys")
        return super().keys()

    def __getitem__(self, k):
        log.append(f"get{k}")
        return super().__getitem__(k)


class Map:
    def __init__(self, *items):
        self.items_ = items

    def keys(self):
        log.append("keys")
        return [k for k, v in self.items_]

    def __getitem__(self, k):
        log.append(f"get{k}")
        for q, v in self.items_:
            if q is k:
                return v
        raise KeyError(k)


def show(name, f):
    log.clear()
    try:
        r = f()
    except Exception as e:
        r = f"{type(e).__name__}: {e}"
    print(name, "|", r, "|", " ".join(log))


a = {K(1, "a"): 1, K(2, "a"): 2}
b = {K(2, "b"): 3, K(3, "b"): 4}
m = Map((K(2, "m"), 5), (K(4, "m"), 6))
sources = {"dict": b, "subclass": Sub(b), "own iterator": Own(b), "mapping": m, "proxy": types.MappingProxyType(b),
           "default": collections.defaultdict(int, b), "pairs": [(K(2, "p"), 7)], "integer": 5, "bad pairs": [1], "long pairs": [(1, 2, 3)], "short pairs": ["a"]}


def ior(x):
    d = dict(a)
    d |= x
    return d


def update(x):
    d = dict(a)
    d.update(x)
    return d


def rest(x):
    match x:
        case {**r}:
            return type(r).__name__, r
    return "no match"


def rest1(x):
    match x:
        case {2: v, **r}:
            return v, r
    return "no match"


for name, x in sources.items():
    show(f"{name} display", lambda: {**x})
    show(f"{name} two", lambda: {**a, **x})
    show(f"{name} after", lambda: {**x, **a})
    show(f"{name} |=", lambda: ior(x))
    show(f"{name} update", lambda: update(x))
    show(f"{name} rest", lambda: rest(x))
    show(f"{name} key and rest", lambda: rest1(x))

print("keys of a pattern")


class N:
    one, two, uno = K(1, "n"), K(2, "n"), K(1, "u")
    listed = []
    text = "a"


def keys(x):
    match x:
        case {N.one: v, N.two: w, **r}:
            return v, w, r
    return "no match"


def twice(x):
    match x:
        case {N.one: v, N.uno: w}:
            return v, w
    return "no match"


def text(x):
    match x:
        case {"a": v, N.text: w}:
            return v, w
    return "no match"


def nohash(x):
    match x:
        case {N.listed: v}:
            return v
    return "no match"


show("two", lambda: keys(a))
show("one missing", lambda: keys(b))
show("larger", lambda: keys({**a, **b}))
show("twice", lambda: twice(a))
show("text", lambda: text({"a": 1, "b": 2}))
show("no hash", lambda: nohash({1: 2}))


class Get(collections.UserDict):
    def __getattribute__(self, name):
        if name == "get":
            log.append("get?")
        return super().__getattribute__(name)


show("get", lambda: keys(Get(a)))


class Finds(dict):
    def get(self, k, default=None):
        log.append(f"get{k}")
        return "found"


def finds(x):
    match x:
        case {"x": v}:
            print("x is", v)
    match x:
        case {"x": v, **r}:
            return v, r


show("a key that is not there", lambda: finds(Finds(y=1)))

print("a dict that changes")


class Grows(K):
    __hash__ = K.__hash__

    def __eq__(self, other):
        d[len(d) + 100] = 0
        return True


d = {Grows(1): 1, Grows(2): 2}
e = {Grows(1): 1, Grows(2): 2}
show("update", lambda: e.update(d))

print("classes that redefine what they are read with")


class OwnIter(dict):
    def __iter__(self):
        log.append("iter")
        return super().__iter__()

    def keys(self):
        log.append("keys")
        return ["b"]

    def __getitem__(self, k):
        return "own", super().__getitem__(k)


class OwnKeys(dict):
    keys, __getitem__ = OwnIter.keys, OwnIter.__getitem__


class Ordered(collections.OrderedDict):
    def __getitem__(self, k):
        log.append(f"get{k}")
        return "own", dict.__getitem__(self, k)


class OrderedKeys(collections.OrderedDict):
    keys = OwnIter.keys

    def items(self):
        log.append("items")
        return super().items()

    def update(self, *args):
        log.append("update")
        return super().update(*args)


class Default(collections.defaultdict):
    __getitem__ = Ordered.__getitem__

    def __init__(self, **kw):
        super().__init__(int, kw)


def f(**k):
    return k


for c in (OwnIter, OwnKeys, Ordered, OrderedKeys, Default):
    x = c(a=1, b=2)
    print(c.__name__)
    show("dict()", lambda: dict(x))
    show("dict() and more", lambda: dict(x, z=1))
    show("dict(**x)", lambda: dict(**x))
    show("{**x}", lambda: {**x})
    show("|=", lambda: ior(x))
    show("{} |", lambda: {} | x)
    show("{1: 2} |", lambda: {1: 2} | x)
    show("| {1: 2}", lambda: x | {1: 2})
    show("x | x", lambda: x | x)
    show("dict.copy", lambda: dict.copy(x))
    show("copy", lambda: x.copy() if c is not Default else None)
    show("f(**x)", lambda: f(**x))
    show("f(c=1, **x)", lambda: f(c=1, **x))
    show("rest", lambda: rest(x))
    show("type()", lambda: [k for k in type("T", (), x).__dict__ if k[0] != "_"])
    show("OrderedDict()", lambda: collections.OrderedDict(x))
    show("format", lambda: "{b}".format(**x))
    show("format_map", lambda: "{b}".format_map(x))
    show("%", lambda: "%(b)s" % x)
    show("==", lambda: x == {"a": 1, "b": 2})
    show("fromkeys", lambda: dict.fromkeys(x))
    show("views", lambda: (list(x), sorted(x.items()), [*x.values()], len(x), "a" in x))
    show("repr", lambda: repr(x))


class Pairs:
    def items(self):
        log.append("items")
        return [(1, 2)]


show("OrderedDict of something with items", lambda: collections.OrderedDict(Pairs()))
show("dict of something with items", lambda: dict(Pairs()))
