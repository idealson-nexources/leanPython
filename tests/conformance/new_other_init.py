# The arguments of a built-in constructor called for a subclass that has its own `__init__`.
import datetime
import decimal
import io
import itertools
import mmap
import queue
import random


def tell(f, *a, **k):
    try:
        r = f(*a, **k)
    except Exception as e:
        return f"{type(e).__name__}: {e}"
    return "ok" if len(object.__repr__(r)) else ""


def sub(base):
    """With its own `__init__`, and without."""
    return (type("Own", (base,), {"__init__": lambda self, *a, **k: None}), type("Plain", (base,), {}))


print("-- parameters with names: all is checked")
for base, args in [(str, ("a",)), (str, (b"a", "ascii", "strict")), (bytes, (b"a",)), (bytes, ("a", "ascii", "strict")), (int, ("7",)), (int, ("7", 8)),
                   (complex, (1, 2)), (enumerate, ([], 1)), (decimal.Decimal, ("1", None)), (itertools.count, (1, 2)), (itertools.repeat, (1, 2)),
                   (itertools.accumulate, ([],)), (itertools.groupby, ([], None)), (itertools.compress, ([], [])), (itertools.batched, ([], 2)),
                   (itertools.combinations, ([], 2)), (itertools.permutations, ([], 2)), (datetime.date, (1, 2, 3)), (zip, ([], []))]:
    for c in sub(base):
        print(base.__name__, len(args), c.__name__, "|", tell(c, *args), "|", tell(c, *args, bogus=1), "|", tell(c, *args, *args, *args, *args) if base is not zip else "")

print("-- parameters without names: keywords are left to `__init__`")
for base, args in [(float, ("1",)), (tuple, ([1],)), (frozenset, ([1],)), (filter, (None, [])), (map, (None, [])), (reversed, ([],)), (itertools.cycle, ([],)),
                   (itertools.chain, ([], [])), (itertools.islice, ([], 1)), (itertools.pairwise, ([],)), (itertools.starmap, (None, [])),
                   (itertools.takewhile, (None, [])), (itertools.dropwhile, (None, [])), (itertools.filterfalse, (None, []))]:
    for c in sub(base):
        print(base.__name__, c.__name__, "|", tell(c, *args), "|", tell(c, *args, bogus=1))
for base in (float, tuple, filter, itertools.takewhile):
    print(base.__name__, tell(sub(base)[0], 1, 2, 3), "|", tell(sub(base)[0], 1, 2, 3, bogus=1))

print("-- no parameters")
for base in (queue.SimpleQueue,):
    own, plain = sub(base)
    print(base.__name__, tell(own), tell(own, 1, 2), tell(own, bogus=1), tell(own, 1, bogus=1), tell(plain), "|", tell(plain, bogus=1))

print("-- all is for `__init__`")
for base in (list, dict, set, bytearray, io.StringIO, io.BytesIO, random.Random, random.SystemRandom):
    own, plain = sub(base)
    print(base.__name__, tell(own), tell(own, 1, 2, 3, 4, 5), tell(own, 1, bogus=1), tell(plain))


class Dice(random.Random):
    def __init__(self, sides, seed, *, name="d"):
        super().__init__(seed)
        self.sides, self.name = sides, name

    def roll(self):
        return self.randrange(self.sides) + 1


d = Dice(6, 42, name="x")
print(d.name, [d.roll() for _ in range(8)], random.Random(42).random())


class Name(str):
    def __new__(cls, text, extra=None, **more):
        return super().__new__(cls, text)

    def __init__(self, text, extra=None, **more):
        self.extra, self.more = extra, more


n = Name("abc", 1, k=2)
print(n, n.extra, n.more)


class Plain(str):
    def __init__(self, text, extra=None):
        self.extra = extra


for a, k in [(("abc",), {}), ((b"abc", "ascii"), {}), (("abc",), {"extra": 1}), (("abc", 1), {}), ((), {"object": 5}), (("a", "b", "c", "d"), {})]:
    print(a, k, tell(Plain, *a, **k))

# too few and too many arguments of the iterators of a deque
import collections
for t in type(iter(collections.deque())), type(reversed(collections.deque())):
    for a in (), (1,), (collections.deque([1, 2]),), (collections.deque([1, 2]), 1), (1, 2, 3):
        try: print(t.__name__, list(t(*a)))
        except TypeError as e: print(t.__name__, e)
