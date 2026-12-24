# Classes made in great number: the time of each does not grow with the number of those before, dropped or not, and `__subclasses__()` gives
# those that live, in the order in which they were made.
import gc, time, weakref

def timed(what, limit, f, *a):
    t = time.process_time(); r = f(*a); t = time.process_time() - t
    # CPython takes less than half a second for each; a time that grows with the square of the number is over the limit
    print(what, "in time" if t < limit else f"took {t:.1f} s")
    return r
def make(n, *bases):
    for i in range(n): type(f"C{i}", bases, {"number": i})
def keep(n, *bases): return [type(f"K{i}", bases, {"number": i}) for i in range(n)]
def names(c): return [x.__name__ for x in c.__subclasses__()]

timed("20,000 dropped", 5, make, 20000)
class Base:
    def __init_subclass__(cls, **kw): Base.count += 1
    count = 0
class Other: pass
timed("20,000 dropped, of a class of the program", 5, make, 20000, Base)
gc.collect(); print(names(Base), Base.count)
kept = timed("4,000 kept", 5, keep, 4000, Base, Other)
print(names(Base) == names(Other) == [f"K{i}" for i in range(4000)])

# a change of the base is seen by all, special methods too
Base.__len__ = lambda self: self.number; Base.attribute = "seen"
print(all(len(kept[i]()) == i and kept[i].attribute == "seen" for i in range(0, 4000, 399)))
del Base.__len__
try: len(kept[5]())
except TypeError as e: print(e)

# the end of some, among those that stay
ended = []
marks = [weakref.ref(c, lambda r, i=i: ended.append(i)) for i, c in enumerate(kept)]
del kept[1::2]; gc.collect()
print(len(ended), sorted(ended) == list(range(1, 4000, 2)), sum(m() is not None for m in marks))
print(names(Base) == names(Other) == [f"K{i}" for i in range(0, 4000, 2)])
del kept[100:]; gc.collect(); print(len(ended), names(Base) == [f"K{i}" for i in range(0, 200, 2)])
class Last(Base): pass
class Deeper(Last): pass
print(names(Base)[-2:], names(Last), Last.__mro__ == (Last, Base, object), len(ended))
kept.clear(); marks.clear(); del Deeper, Last; gc.collect(); print(names(Base), names(Other), type.__subclasses__(Base))

# a class without a cycle but its own, given as base for a moment, a thousand times over
def moment(n):
    for i in range(n):
        class Parent: pass
        class Child(Parent): pass
        assert Parent.__subclasses__() == [Child]
timed("5,000 pairs", 5, moment, 5000)
