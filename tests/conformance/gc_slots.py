# What `gc` tells of the values of `__slots__`.
import gc


class T:
    pass


class S:
    __slots__ = ("v", "w", "unset")


class Sub(S):
    __slots__ = ("x",)


class WithDict(S):
    pass


class L(list):
    __slots__ = ("v",)


def names(xs):
    return sorted(type(x).__name__ if not isinstance(x, type) else x.__name__ for x in xs)


s = S()
print(names(gc.get_referents(s)))
s.v = T()
s.w = [T()]
print(names(gc.get_referents(s)))
print(any(x is s.v for x in gc.get_referents(s)), any(x is s.w for x in gc.get_referents(s)))
print(sum(type(o) is T for o in gc.get_objects()))
print([type(x).__name__ for x in gc.get_referrers(s.v)], [type(x).__name__ for x in gc.get_referrers(s.w)])

# deleted, then set again
t = s.v
del s.v
print(names(gc.get_referents(s)), [type(x).__name__ for x in gc.get_referrers(t) if type(x) is S])
s.v = t
print([type(x).__name__ for x in gc.get_referrers(t) if type(x) is S])
del t

# slots of a base class, and beside a dictionary or a native payload
u = Sub()
u.v, u.x = [1], [2]
print(names(gc.get_referents(u)))
d = WithDict()
d.v = [1]
d.other = {}
print([type(x).__name__ for x in gc.get_referrers(d.v)])
b = L([T()])
b.v = T()
print(names(gc.get_referents(b)))
print([type(x).__name__ for x in gc.get_referrers(b.v)])

# reached through slots only
s.v = [[[T()]]]
print(sum(type(o) is T for o in gc.get_objects()))
del s, d, b
gc.collect()
print(sum(type(o) is T for o in gc.get_objects()))
