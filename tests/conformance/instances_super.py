# Creating instances with and without __init__/__new__, and what super() finds.
import abc


def show(f, *a, **k):
    try:
        r = f(*a, **k)
        print(type(r).__name__, r if isinstance(r, (int, str, tuple, list)) else vars(r) if hasattr(r, "__dict__") else "-")
    except Exception as e:
        print(type(e).__name__, e)


class E: pass
class Slots: __slots__ = "a", "b"
class SubE(E): __slots__ = ()
class Int(int): pass
class Exc(Exception): pass
class Lst(list): pass
class New:
    def __new__(cls, *a): return super().__new__(cls)
class NewOther:
    def __new__(cls): return 5
class Ini:
    __init__ = object.__repr__
class IniObj:
    __init__ = object.__init__
class Abs(abc.ABC):
    @abc.abstractmethod
    def f(self): pass
class Meta(type):
    def __call__(cls, *a): return "meta", a
class WithMeta(metaclass=Meta): pass
class Del:
    def __del__(self): print("del")
class BadIni:
    def __init__(self): return 1


for c in E, Slots, SubE, Int, Exc, Lst, New, NewOther, Ini, IniObj, Abs, WithMeta, Del, BadIni:
    show(c); show(c, 1); show(c, x=1)
E.__init__ = lambda self, x=3: setattr(self, "x", x)
show(E); show(SubE)
del E.__init__
E.__new__ = lambda cls: 7
show(E)


class A:
    k = "A.k"
    def __init__(self, x): self.x = x
    def f(self): return "A.f", self.x
    @classmethod
    def c(cls): return "A.c", cls.__name__
    @staticmethod
    def s(): return "A.s"
    @property
    def p(self): return "A.p", self.x


class B(A):
    k = "B.k"
    def __init__(self, x):
        super().__init__(x + 1)
        self.g = super().f
    def f(self): return "B.f", super().f(), super().k, super().c(), super().s(), super().p
    @classmethod
    def c(cls): return "B.c", super().c()
    @property
    def p(self): return "B.p", super().p
    def k2(self): return super().__class__.__name__, super(B, self).__self__ is self, super().__thisclass__.__name__
    def none(self): return super().nothing
    def rep(self): return super().__repr__() == object.__repr__(self)


class M:
    def f(self): return "M.f", super().f()


class C(B, M): pass
class D(B, M, A):
    def f(self): return "D.f", super().f()


b = B(1)
print(b.x, b.f(), b.g(), b.c(), B.c(), b.p, b.k2(), b.rep())
show(b.none)
try:
    print(C.__mro__)
except NameError as e:
    print(e)
d = D(5)
print(d.f(), d.p, d.g(), [c.__name__ for c in D.__mro__])
b.f = lambda: "own"
print(super(B, b).f(), super(D, d).f()[0], super(B, d).f()[0])
show(super, B, 3); show(super, A, B); show(lambda: super(B, E))


class Like:
    __class__ = property(lambda s: B)
    x = 9


print(super(B, Like()).f())


class Mt(type):
    def m(cls): return "Mt.m", cls.__name__
class Mt2(Mt):
    def m(cls): return "Mt2.m", super().m()
class X(metaclass=Mt2): pass
print(X.m())
A.f = 12
print(super(B, b).f)
A.f = lambda self: "new"
print(super(B, b).f())
def f(self): return super().f()
try: f(b)
except RuntimeError as e: print(e)
def g(self): __class__; self = None; return super()
