import sys, iterslots
from iterslots import Count, Box, Never, Stop

def show(name, f):
    try: r = f()
    except BaseException as e: r = f"{type(e).__name__}: {e}"
    print(name, r)

def yields(c): return (yield from c)
def result(c):
    g = yields(c); out = []
    while True:
        try: out.append(next(g))
        except StopIteration as e: return out, e.value

class Own(Count):
    def __next__(self): return super().__next__() * 10
class OwnIter(Count):
    def __iter__(self): return iter("ab")
class Same(Count): pass
class NoIter(Count): __iter__ = None
class Stops(Count):
    def __next__(self): raise Stop("in Python")

for mode in range(5):
    print("-- mode", mode)
    show("list", lambda: list(Count(3, mode)))
    show("for", lambda: [x for x in Count(2, mode)])
    show("next", lambda: next(Count(0, mode)))
    show("default", lambda: next(Count(0, mode), "end"))
    show("__next__", lambda: Count(0, mode).__next__())
    show("sum", lambda: sum(Count(4, mode)))
    show("unpack", lambda: (lambda a, b: (a, b))(*Count(2, mode)))
    show("yield from", lambda: result(Count(2, mode)))
    show("zip", lambda: list(zip(Count(2, mode), "abc")))
    show("map", lambda: list(map(str, Count(2, mode))))
    show("in", lambda: 7 in Count(3, mode))
    for c in Own, OwnIter, Same, NoIter, Stops: show(c.__name__, lambda: list(c(2, mode)))
    show("box", lambda: list(Box(Count(2, mode))))

print("-- others")
show("box of a list", lambda: list(Box(iter([1, 2]))))
show("box of a number", lambda: iter(Box(5)))
show("box of a box", lambda: iter(Box(Box(5))))
show("box without", lambda: [x for x in Box(None)])
show("next of a box", lambda: next(Box(5)))
for o in "abc", [1], b"x", Box([1, 2]), Box("ab"), Box({1: 2}): show("box of " + type(o).__name__, lambda: list(Box(o)))
class Py:
    n = 2
    def __next__(self):
        self.n -= 1
        if self.n < 0: raise StopIteration
        return self.n
class Late: pass
def gen(): yield 1; yield 2
import itertools, io, collections
for o in Py(), gen(), map(str, [1, 2]), zip("ab"), itertools.count(), io.StringIO("a\nb"), iter({1: 2}.items()), iter(collections.deque([1])), reversed([1, 2]), enumerate("a"), iter(range(2)), iter(int, 0), Late(), Never(), None.__class__:
    show("box of " + type(o).__name__, lambda: list(itertools.islice(Box(o), 3)))
late = Late(); Late.__next__ = lambda self: 5
show("late", lambda: list(itertools.islice(Box(late), 3)))
del Late.__next__
show("late", lambda: list(itertools.islice(Box(late), 3)))
show("never", lambda: list(Never()))
show("next never", lambda: next(Never()))
show("in never", lambda: 1 in Never())
Same.__next__ = lambda self: "later" if self.__dict__.setdefault("n", []).append(1) or len(self.n) < 3 else next(iter([]))
show("changed", lambda: list(Same(2)))
del Same.__next__
show("back", lambda: list(Same(2)))
try: raise KeyError("around")
except KeyError:
    print(list(Count(2, 1)), sys.exception().args)
c = Count(1, 0); n = sys.getrefcount(c)
for i in range(5): iter(c); next(c, None)
print(sys.getrefcount(c) - n)
