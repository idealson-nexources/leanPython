# The class by which `super` looks is found once, when the object is made, and kept (`supercheck` and `obj_type` in typeobject.c).
import copy, gc, pickle


class Base:
    far = "Base"

    def who(self): return "Base.who", type(self).__name__

    @classmethod
    def made(cls, *a): return "Base.made", cls.__name__, a

    @staticmethod
    def alone(*a): return "Base.alone", a

    @property
    def prop(self): return "Base.prop", type(self).__name__


class C(Base):
    far = "C"

    def who(self): return "C.who"

    def zero(self): return super().far

    def zero_call(self): return super().who()

    def zero_class(self): return super().made(1)

    def zero_missing(self): return super().nowhere

    def zero_kept(self): return super()

    def two(self): return super(C, self).far

    def zero_dunder(self): return super().__class__


class D(C):
    far = "D"


class Other(Base):
    far = "Other"


class Proxy:
    """Says another class than its own, as `unittest.mock` and `weakref.proxy` do."""
    def __init__(self, says): self.asked, self.says = 0, list(says)

    @property
    def __class__(self):
        self.asked += 1
        r = self.says[min(self.asked, len(self.says)) - 1]
        if isinstance(r, Exception): raise r
        return r


def show(what, run):
    try: r = run()
    except Exception as e: r = f"{type(e).__name__}: {e}"
    print(what, r)


print("-- an object that says its class")
p = Proxy([C]); s = super(C, p)
print(p.asked, s.far, s.far, s.who(), s.made(2), s.alone(3), s.prop, p.asked)
print(s.__thisclass__.__name__, s.__self__ is p, s.__self_class__.__name__, s.__class__.__name__, p.asked)
print(repr(s), p.asked)
show("missing", lambda: s.nowhere)
print(hasattr(s, "nowhere"), getattr(s, "nowhere", 5), p.asked)
print([getattr(x, "__name__", type(x).__name__) for x in gc.get_referents(s)])

print("-- it answers something else later")
p = Proxy([D, C, Other, int]); s = super(C, p)
print(s.far, s.__self_class__.__name__, s.far, p.asked)
p = Proxy([C, ValueError("later")]); s = super(C, p)
print(s.far, s.who(), s.__self_class__.__name__, p.asked)

print("-- what is refused")
for says in [Other], [5], [AttributeError("no")], [ValueError("bad")], [Proxy]:
    p = Proxy(says); show(getattr(says[0], "__name__", says[0]), lambda: super(C, p)); print(p.asked)

print("-- without arguments: once for each time that the text says super()")
for name in "zero", "zero_call", "zero_class", "two", "zero_dunder", "zero_missing":
    p = Proxy([D]); show(name, lambda: getattr(C, name)(p)); print(p.asked)
p = Proxy([D]); s = C.zero_kept(p); print(s.far, s.who(), s, p.asked)

print("-- the class of the object changes")
o = D(); s = super(C, o); t = super(D, o)
o.__class__ = Other
print(s.far, t.far, s.__self_class__.__name__, repr(s), s.made(), s.who())
show("again", lambda: super(C, o))
o = D(); s = C.zero_kept(o); o.__class__ = C
print(s.far, s.__self_class__.__name__, super(C, o).__self_class__.__name__)

print("-- the bases change")
class E(C): pass
o = E(); s = super(E, o)
print(s.far); E.__bases__ = (Other,); print(s.far, s.__self_class__.__name__)

print("-- a class as the object")
class Meta(type):
    def meth(cls): return "Meta.meth", cls.__name__
class Meta2(Meta):
    def meth(cls): return "Meta2.meth"
class M(metaclass=Meta2): pass
s = super(Meta2, M); print(s.meth(), s.__self_class__.__name__, repr(s))
s = super(C, D); print(s.far, s.made(), s.__self_class__.__name__, repr(s), s.who.__qualname__)
class SaysType:
    @property
    def __class__(self): return Meta2
s = super(Meta2, SaysType()); print(s.__self_class__.__name__, repr(s))

print("-- a class of super, and __init__")
class Sup(super):
    more = 1
p = Proxy([D]); s = Sup(C, p)
print(s.far, s.who(), s.more, s.__self_class__.__name__, repr(s), p.asked)
p = Proxy([D]); s = super.__new__(super); print(repr(s), s.__self_class__)
s.__init__(C, p); print(s.far, s.made(), repr(s), p.asked)
s = super(C); print(repr(s), s.__self_class__, s.__self__)

print("-- a super without object, as an attribute")
class Holder(C): pass
Holder.up = super(Holder)
h = Holder(); print(h.up.far, h.up.__self_class__.__name__)
u = super(C); p = Proxy([D]); b = u.__get__(p)
print(b.far, b.far, b.__self_class__.__name__, p.asked, b.__get__(5) is b)
class HSup(super): pass
b = HSup(C).__get__(p); print(type(b).__name__, b.far, p.asked)

print("-- copy, pickle, equality")
p = Proxy([D]); s = super(C, p)
c = copy.copy(s); print(type(c).__name__, c is p, p.asked)
show("pickle", lambda: type(pickle.loads(pickle.dumps(super(C)))).__name__)
print(s == s, s == super(C, p), hash(s) == hash(s), bool(s))

print("-- it uses itself")
class Self:
    ready = False
    @property
    def __class__(self): return D if not Self.ready else (sup.far and C)
q = Self(); sup = super(C, q); Self.ready = True
print(sup.far, q.__class__.__name__)

print("-- what is said wrong, and __new__ that says nothing of it")
for a in [(5, 6), (C, 5), (C, D(), 3), (C, None), (C, int), (type, C)]:
    show(len(a), lambda: super(*a))
show("new", lambda: super.__new__(super, 5, 6))
show("again", lambda: super.__init__(super(C, D()), C, 5))
o = D(); s = super(C, o); super.__init__(s, C, o); print(s.far, s.__self_class__.__name__)

print("-- the class is held")
class Last(C): pass
import weakref
o = Last(); s = super(C, o); o.__class__ = Other; w = weakref.ref(Last); del Last; gc.collect()
print(w() is s.__self_class__); del s; gc.collect(); print(w())

print("-- a plain super object as a key")
for s in super(C, D()), super(C, D), super(C):
    print(hash(s) == hash(s), len({s, s}), {s: 1}[s])

print("-- without a first argument by position")
class N(C):
    def star(*a): return super()
    def named(*, a=1): return super()
    def both(self, *a): return super().far
show("star", lambda: N().star())
show("named", lambda: N.named())
show("both", lambda: N().both(1))
