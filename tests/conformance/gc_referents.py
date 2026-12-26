# `gc.get_referents`: what `tp_traverse` visits, in its order, type by type
import collections
import functools
import gc
import operator


def show(*objects):
    for o in objects:
        print(type(o).__name__, [x if isinstance(x, (int, str, float, tuple, type(None))) and "0x" not in repr(x) else getattr(x, "__name__", None) or type(x).__name__ if not isinstance(x, dict) or len(x) > 5 else x
                                 for x in gc.get_referents(o)])


show([4, 5, 6, 7], (4, 5, "a", 7.5), [], ())
# a table whose keys are all texts shows its values only
show({1: 2, 3: 4}, {"a": 1, "b": 2}, {"a": 1, 2: 3}, {}, collections.OrderedDict(a=1, b=2), collections.defaultdict(int, a=1), collections.Counter("aab"))
show({5, 6, 7}, frozenset([1]), slice(1, 2, 3), collections.deque([1, 2, 3]), iter([1, 2]), iter((1, 2)))
# nothing: what the collector does not follow
print(gc.get_referents(5, "a", b"c", 2.5, None, object(), int, range(3)))


class Plain:
    pass


class List(list):
    pass


class Tuple(tuple):
    pass


class Slots:
    __slots__ = ("b", "a")


class More(Slots):
    __slots__ = ("c",)


class Both(More):
    pass


class Deque(collections.deque):
    pass


class Dict(dict):
    pass


p = Plain()
show(p)
p.x = 1
p.y = "b"
show(p)
o = List([1, 2, 3])
show(o)
o.q = 9
show(o, Tuple((1, 2, 3)))
for C in Slots, More, Both:
    o = C()
    o.b = 1
    show(o)
    o.a = 2
    if C is not Slots:
        o.c = 3
    if C is Both:
        o.d = 4
    show(o)
o = Deque([1, 2])
o.z = 5
show(o)
o = Dict(a=1)
o.z = 5
show(o)


class E(ValueError):
    pass


e = E(1, 2)
show(e)
e.note = 1
e.__cause__ = KeyError(3)
show(e, OSError(2, "no", "file"), StopIteration(7), StopIteration(), SystemExit(3), ImportError("m", name="n", path="p"), KeyError("k"))
show(ExceptionGroup("g", [ValueError(1)]), NameError("x", name="n"), AttributeError("x", name="n", obj=5))


def f(a=1, *, b=2) -> int:
    "text"
    return p


def g():
    return 1


f.mark = 3
show(f, g, functools.partial(f, 1, b=3), property(len, None, None, "d"), property(f), staticmethod(f), classmethod(f))
show(p.__init__, len, [].append, List.append)


class M:
    def m(self):
        pass


show(M().m)


def outer():
    c = 5
    return lambda: c


show(outer().__closure__[0], outer())
show(zip([1], [2]), enumerate([1]), map(len, [1]), filter(None, [1]))
print([type(x).__name__ for x in gc.get_referents(Plain)], [x is Plain.__mro__ or x is Plain.__base__ for x in gc.get_referents(Plain)])
# the objects themselves, not copies
l = [[1], [2]]
print(gc.get_referents(l)[0] is l[1], gc.get_referents(p.__dict__)[1] is p.y, gc.get_referents(f)[0] is f.__code__)
