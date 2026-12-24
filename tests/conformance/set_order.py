# The order in which sets are walked. For numbers, and tuples of numbers, it is the same in every run of CPython, and programs print it:
# it depends on the sizes of the tables, on the marks that deleted elements leave, and on the way each operation goes about it.
import collections
import marshal
import pickle
import random

r = random.Random(12)


def digest(orders):
    n = 0
    for o in orders:
        n = n * 1000003 + len(o)
        for x in o:
            n = (n * 31 + hash(x)) % (2**61 - 1)
    return n


def ints(n):
    return [r.randrange(500) for _ in range(n)]


def pairs(n):
    return [(r.randrange(30), r.randrange(30)) for _ in range(n)]


class S(set):
    pass


class F(frozenset):
    pass


class D(dict):
    pass


def removed(a, b):
    s = set(a)
    for x in b:
        s.discard(x)
    for x in a[: len(a) // 2]:
        s.discard(x)
        s.add(x)
    return s


def popped(a, b):
    s = set(a)
    out = [s.pop() for _ in range(len(s) // 2)]
    s.update(b)
    out += [s.pop() for _ in range(len(s) // 2)]
    s.clear()
    s.update(a)
    return out + list(s) + [s.pop() for _ in range(len(s) // 3)] + list(s)


def grown(a, b):
    s = set()
    for i, x in enumerate(a + b):
        s.add(x)
        if i % 3 == 2:
            s.remove(x)
    return s


def inplace(f):
    def run(a, b):
        s = set(a)
        t = s
        s = f(s, b)
        assert t is s
        return s
    return run


def method(name, *kinds):
    def run(a, b):
        s = set(a)
        assert getattr(s, name)(*[k(b[i::len(kinds)]) for i, k in enumerate(kinds)]) is None
        return s
    return run


def ior(s, o): s |= o; return s
def iand(s, o): s &= o; return s
def isub(s, o): s -= o; return s
def ixor(s, o): s ^= o; return s


def again(s, xs):
    # what the table is like shows in what comes next
    s = s if type(s) in (set, S) else set(s)
    for x in xs:
        s.add(x)
    return s


fk = dict.fromkeys
Od = collections.OrderedDict
dd = collections.defaultdict
operations = {
    "list": lambda a, b: set(a),
    "tuple": lambda a, b: set(tuple(a)),
    "generator": lambda a, b: set(x for x in a),
    "comprehension": lambda a, b: {x for x in a},
    "dict": lambda a, b: set(fk(a)),
    "dict subclass": lambda a, b: set(D(fk(a))),
    "keys": lambda a, b: set(fk(a).keys()),
    "set of set": lambda a, b: set(set(a)),
    "set of large set": lambda a, b: set(set(a + b) - set(b)),
    "frozenset": lambda a, b: frozenset(a),
    "frozenset of set": lambda a, b: frozenset(set(a)),
    "subclasses": lambda a, b: S(F(S(a))),
    "copy": lambda a, b: set(a).copy(),
    "copy of removed": lambda a, b: removed(a, b).copy(),
    "copy of copy": lambda a, b: set(a).copy().copy(),
    "display": lambda a, b: {*a, *b, 7},
    "display after": lambda a, b: {3, 11, *a, 7, *set(b)},
    "|": lambda a, b: set(a) | set(b),
    "| frozen": lambda a, b: frozenset(a) | frozenset(b),
    "| itself": lambda a, b: (lambda s: s | s)(set(a)),
    "&": lambda a, b: set(a) & set(b),
    "& itself": lambda a, b: (lambda s: s & s)(set(a)),
    "& subclass": lambda a, b: S(a) & F(b),
    "-": lambda a, b: set(a) - set(b),
    "- few": lambda a, b: set(a) - set(b[:2]),
    "- itself": lambda a, b: (lambda s: s - s)(set(a)),
    "^": lambda a, b: set(a) ^ set(b),
    "^ itself": lambda a, b: (lambda s: s ^ s)(set(a)),
    "union()": lambda a, b: set(a).union(),
    "union": lambda a, b: set(a).union(b, fk(a), set(b)),
    "union dict": lambda a, b: set(a).union(fk(b)),
    "intersection()": lambda a, b: set(a).intersection(),
    "intersection": lambda a, b: set(a).intersection(b),
    "intersection 2": lambda a, b: set(a).intersection(set(a[1:] + b), fk(a)),
    "difference()": lambda a, b: set(a).difference(),
    "difference": lambda a, b: set(a).difference(b),
    "difference dict": lambda a, b: set(a).difference(fk(b)),
    "difference 3": lambda a, b: set(a).difference(set(b[:4]), b[4:8], fk(b)),
    "symmetric": lambda a, b: set(a).symmetric_difference(b),
    "symmetric dict": lambda a, b: set(a).symmetric_difference(fk(b)),
    "|=": inplace(lambda s, b: ior(s, set(b))),
    "&=": inplace(lambda s, b: iand(s, set(b))),
    "-=": inplace(lambda s, b: isub(s, set(b))),
    "^=": inplace(lambda s, b: ixor(s, set(b))),
    "|= itself": inplace(lambda s, b: ior(s, s)),
    "&= itself": inplace(lambda s, b: iand(s, s)),
    "-= itself": inplace(lambda s, b: isub(s, s)),
    "^= itself": inplace(lambda s, b: ixor(s, s)),
    "update": method("update", list),
    "update 3": method("update", set, fk, tuple),
    "intersection_update()": method("intersection_update"),
    "intersection_update": method("intersection_update", list, set),
    "difference_update": method("difference_update", list),
    "difference_update 3": method("difference_update", set, fk, tuple),
    "symmetric_update": method("symmetric_difference_update", list),
    "symmetric_update dict": method("symmetric_difference_update", fk),
    "discard, add": removed,
    "pop": popped,
    "add, remove": grown,
    "keys &": lambda a, b: fk(a).keys() & b,
    "keys & set": lambda a, b: fk(a).keys() & set(b),
    "set & keys": lambda a, b: set(a) & fk(b).keys(),
    "keys & frozenset": lambda a, b: fk(a).keys() & frozenset(b),
    "keys & keys": lambda a, b: fk(a).keys() & fk(b).keys(),
    "keys |": lambda a, b: fk(a).keys() | b,
    "keys | set": lambda a, b: fk(a).keys() | set(b),
    "frozenset | keys": lambda a, b: frozenset(a) | fk(b).keys(),
    "list | keys": lambda a, b: a | fk(b).keys(),
    "keys -": lambda a, b: fk(a).keys() - b,
    "list - keys": lambda a, b: a - fk(b).keys(),
    "keys ^": lambda a, b: fk(a).keys() ^ b,
    "keys ^ keys": lambda a, b: fk(a).keys() ^ fk(b).keys(),
    "keys of subclass": lambda a, b: D(fk(a)).keys() | b,
    "keys of defaultdict": lambda a, b: dd(int, fk(a)).keys() - b,
    "keys of OrderedDict": lambda a, b: Od(fk(a)).keys() ^ Od(fk(b)).keys(),
    "items &": lambda a, b: fk(a).items() & fk(b).items(),
    "items |": lambda a, b: fk(a).items() | fk(b, 1).items(),
    "items -": lambda a, b: fk(a).items() - fk(b).items(),
    "items ^": lambda a, b: fk(a).items() ^ fk(b).items(),
    "items ^, other values": lambda a, b: fk(a, 1).items() ^ {x: hash(x) % 2 for x in b}.items(),
    "items ^ set": lambda a, b: fk(a, 1).items() ^ set(fk(b, 1).items()),
    "pickle": lambda a, b: pickle.loads(pickle.dumps(set(a))),
    "marshal": lambda a, b: marshal.loads(marshal.dumps(frozenset(a))),
}
for name, f in operations.items():
    r.seed(5)
    orders = []
    for make in (ints, pairs):
        for n in range(120):
            a, b = make(r.randrange(20)), make(r.randrange(20))
            s = f(a, b)
            orders.append(list(s))
            orders.append(list(again(s, b)))
    a, b = ints(3000), ints(200)
    orders.append(list(f(a, b)))
    orders.append(list(f(b, a)))
    print(f"{name:24}{digest(orders)}")
print(set(set([88, 24, 0, 8, 16])), {40, 8, 0} | {16, 24}, {1, 9, 17} ^ {9, 25})

# sets that the compiler makes
orders = []
r.seed(6)
for n in range(200):
    text = "{" + ", ".join(map(str, ints(r.randrange(1, 14)))) + "}"
    space = {}
    exec(f"def f(): return [x for x in {text}]\ndef g(): return list({text})\ndef h():\n    for x in {text}: yield x\n", space)
    orders += [list(space[k]()) for k in "fgh"]
print("constants", digest(orders))

# more than fits: the table grows twice as fast up to 50,000 elements
s = set(range(0, 400000, 7))
for i in range(0, 400000, 21):
    s.discard(i)
t = s | {5}
print("large", digest([list(s), list(t), list(s - {3, 7}), list(s & set(range(100000)))]))

# only what is needed is taken from an iterator
it = iter([5, 1, 2, 3, 4])
print({1, 2}.intersection(it), next(it))
it = iter([3, 4, 1, 2, 3, 4])
print({1, 2}.issubset(it), next(it))
it = iter([1, [], 2])
try:
    set(it)
except TypeError as e:
    print(e, next(it))
s = {1}
it = iter([2, [], 3])
try:
    s.update(it)
except TypeError as e:
    print(e, s, next(it))
s = {1, 2, 3}
try:
    s.intersection_update([1, 2], 5)
except TypeError as e:
    print(e, s)
print(type(frozenset([1]) | {1: 1}.keys()), type({1: 1}.keys() - frozenset([1])), type(F([1]) | {2}), type(S([1]).copy()))


# a comparison that looks at the set, or changes it
class K:
    def __init__(self, n, act=None):
        self.n, self.act = n, act

    def __hash__(self):
        return self.n % 8

    def __eq__(self, other):
        act = self.act or getattr(other, "act", None)
        if act:
            act()
        return isinstance(other, K) and self.n == other.n

    def __repr__(self):
        return f"K{self.n}"


s = {K(1), K(9), 3}
seen = []
look = K(17, lambda: seen.append(len(s)))
s.add(look)
s |= {K(25), look}
print(s, set(seen))
look.act = lambda: s.discard(3)
s.add(K(33))
print(s, len(s))
