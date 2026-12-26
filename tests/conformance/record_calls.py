# Calls of classes and functions that take short ways: the results are those of the long ones.
import sys, weakref, gc, pickle, copy


def show(f, *a, **k):
    try:
        print(repr(f(*a, **k)))
    except Exception as e:
        print(type(e).__name__, e)


# --- super() with a class in place of the instance
class A:
    def __new__(cls, *a, **k):
        print("A.__new__", cls.__name__, a, k)
        return super().__new__(cls)

    @classmethod
    def make(cls, *a):
        return "A.make", cls.__name__, a

    @staticmethod
    def plain(*a):
        return "A.plain", a

    value = 7


class B(A):
    __slots__ = ("x", "y")

    def __new__(cls, x, y=2, *, z=3):
        self = super().__new__(cls, x, z=z)
        self.x = x
        return self

    def __init__(self, x, y=2, *, z=3):
        self.y = y, z

    @classmethod
    def make(cls, *a):
        return super().make(*a), super().plain(1), super().value, super().make.__self__.__name__

    @staticmethod
    def plain(*a):
        return super(B, B).plain(*a), super(B, B).make(2), super(B, B).__class__


b = B(1)
print(b.x, b.y, B(1, 5, z=6).y, B.make(4), B.plain(3))


class Meta(type):
    def __new__(m, name, bases, ns, **kw):
        c = super().__new__(m, name, bases, ns)
        c.kw = kw
        return c

    def __call__(cls, *a, **k):
        o = super().__call__(*a, **k)
        o.made = cls.__name__, len(a)
        return o

    def mro(cls):
        return super().mro()

    def shadow(cls):
        return "Meta.shadow"

    @property
    def data(cls):
        return "Meta.data", cls.__name__

    def __repr__(cls):
        return "<" + super().__repr__() + ">"


class M(metaclass=Meta, tag=1):
    def __init__(self, a, b=2):
        self.ab = a, b

    def shadow(self):
        return "M.shadow"

    data = "hidden"


m = M(1)
print(m.ab, m.made, M.kw, M, M.data, m.data, m.shadow(), M.shadow(m), type(m) is M, type(M) is Meta)
del M.shadow
print(M.shadow())
show(M)
show(lambda: M.missing)
show(lambda: M.__abstractmethods__)
show(lambda: A.__abstractmethods__)
show(lambda: A.missing)
print(A.__name__, M.__name__, A.__dict__["value"], A.mro()[0].__name__, A.__doc__, int.__name__, A.__module__)


# super() of an object that only pretends, and after a change of class
class Fake:
    def __init__(self, c):
        self.c = c

    @property
    def __class__(self):
        return self.c


print(super(B, Fake(B)).value)
show(super, B, Fake(int))
show(super, B, int)
show(super, B, 3)
show(lambda: super(Meta, M).nothing)
show(lambda: super(B, B).nothing)


# --- slots: unset ones stay missing
class S:
    __slots__ = ("a", "b", "c", "__weakref__")

    def __init__(self, a=None):
        if a is not None:
            self.b = a


class T(S):
    __slots__ = ("d",)


class U(S):
    pass


for c in S, T, U:
    s = c()
    show(lambda: s.a)
    show(delattr, s, "a")
    print(gc.get_referents(s) in ([c], [c, None]) or len(gc.get_referents(s)), copy.copy(c(4)).b, hasattr(copy.copy(c(4)), "a"))
    print(s.__reduce_ex__(2)[2:3], c(4).__reduce_ex__(2)[2:3], weakref.ref(s)() is s)
    s.c = 1
    s.a = 2
    print(s.a, s.c, hasattr(s, "b"))
    del s.a
    show(lambda: s.a)
print(pickle.loads(pickle.dumps(T(5))).b, hasattr(U(), "__dict__"), U(1).__dict__)


# --- defaults
def f(a, b=2, c=3, /, d=4):
    return a, b, c, d


for n in range(6):
    show(f, *range(n))
show(f, 1, d=9)
show(f, 1, b=9)
show(f, d=1)
show(f, 1, 2, 3, 4, d=5)
f.__defaults__ = (30, 40)
for n in range(1, 5):
    show(f, *range(n))
f.__defaults__ = None
show(f, 1, 2, 3)
f.__defaults__ = (1, 2, 3, 4)
show(f)


def g(a, *r, k=1, l, m=3, **kw):
    return a, r, k, l, m, kw


show(g, 1)
show(g, 1, 2, l=0)
show(g, 1, 2, 3, l=0, m=5, z=6, a1=7)
g.__kwdefaults__ = {"m": 1, "l": 2, "zz": 3}
show(g, 1)
g.__kwdefaults__ = {"k": 1, "l": 2, "m": 3}
show(g, 1, m=0)
g.__kwdefaults__["l"] = 20
del g.__kwdefaults__["k"]
show(g, 1, k=0)
show(g, 1)
g.__kwdefaults__ = None
show(g, 1, l=1)
t = (1, 2, 3)
print(g(*t, k=1, l=2, m=3), t)


class Str(str):
    def __eq__(self, o):
        return str(self) == o + "x"

    __hash__ = str.__hash__


def star(*a, **k):
    a += (0,)
    k["n"] = 1
    return a, k


d = {"q": 1}
print(star(*t, **d), t, d, star(), star(5), star(z=1))


# --- functions with cells, defaults and names together
def outer(x, y=1, *a, z=2, **k):
    def inner(w=x):
        nonlocal y
        y += 1
        return w, x, y, z, a, k

    return inner


i = outer(5, 6, 7, z=8, o=9)
print(i(), i(1), outer(1)())


def rec(n, acc=0):
    return acc if n == 0 else rec(n - 1, acc=acc + n)


print(rec(100))


def deep(n=0):
    return deep(n=n + 1)


show(deep)


# --- a method called by name, whose object nothing else holds
class End:
    def __init__(self, n):
        self.n = n

    def m(self, k=1):
        print("in", self.n, k)
        return k

    def __del__(self):
        print("end", self.n)


print(End(1).m(k=2), End(2).m(), End.m(End(3), k=4))
e = End(4)
e.m = lambda k: ("own", k)
print(e.m(k=1))
del e


# --- type(x) and bool(x)
class Bad:
    def __bool__(self):
        return 1


class Len:
    def __init__(self, n):
        self.n = n

    def __len__(self):
        return self.n


show(bool, Bad())
show(lambda: bool(Bad()))
show(lambda: bool(Len(-1)))
print(bool(Len(0)), bool(Len(2)), bool(""), bool([0]), bool(None), bool(0.0), type(3), type(type), type(Len(1)).__name__)
show(lambda: type())
show(lambda: type(1, 2))
show(lambda: bool(1, 2))
show(lambda: bool(x=1))
print(type(Fake(int)).__name__, Fake(int).__class__)


# --- what a class gives
class D:
    def __get__(self, o, c):
        return "got", o, c.__name__


class W:
    d = D()
    n = None
    k = int
    f = len
    cm = classmethod(lambda c, x=1: (c.__name__, x))
    sm = staticmethod(max)
    pr = property(lambda s: 1)


class X(W):
    pass


print(X.d, X.n, X.k, X.f("abc"), X.cm(), X.cm(x=2), X.sm(1, 2), type(X.pr).__name__, X().cm(3), X().sm(4, 5), X().d[0])
x = X()
x.cm = 5
x.sm = 6
print(x.cm, x.sm, X.cm(9))
