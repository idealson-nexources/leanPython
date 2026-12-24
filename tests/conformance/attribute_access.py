# Attributes that come from descriptors, `super`, abstract classes, factories and locks: the shorter ways that the interpreter takes must give what the long ones give.
import abc, collections, sys, threading, traceback
from collections import defaultdict, OrderedDict
from collections.abc import Iterable, Mapping, MutableMapping, Sequence, Hashable, Callable, Sized

def err(f, *a):
    try: return f(*a)
    except Exception as e: return type(e).__name__, str(e), getattr(e, "name", None), type(getattr(e, "obj", None)).__name__

# ---- descriptors written in Python, with and without a value in the instance
class Get:
    def __get__(self, o, t=None): return "get", o if o is None else type(o).__name__, t.__name__
class GetSet(Get):
    def __set__(self, o, v): o.__dict__["log"] = v
class GetDel(Get):
    def __delete__(self, o): o.__dict__["log"] = "deleted"
class SetOnly:
    def __set__(self, o, v): o.__dict__["log"] = ("only", v)
class Plain: pass
class Lazy:
    def __set_name__(self, o, n): self.n = n
    def __get__(self, o, t=None):
        if o is None: return self
        v = o.__dict__[self.n] = "computed"
        return v
plain = Plain()
class A:
    get, getset, getdel, setonly, plain, lazy, cls, builtin = Get(), GetSet(), GetDel(), SetOnly(), plain, Lazy(), Plain, len
    static, clsm = staticmethod(lambda *a: ("static", *a)), classmethod(lambda c, *a: ("class", c.__name__, *a))
    chained = classmethod(property(lambda c: c.__name__))
    odd = classmethod(len)
    bound = "abc".upper
    @property
    def prop(self): return "prop"
class B(A): pass
names = [n for n in vars(A) if not n.startswith("__")]
def show(v): return "itself" if v is a else "plain" if v is plain else v if isinstance(v, (str, tuple, type)) else type(v).__name__
a = B()
for own in False, True:
    if own:
        for n in names: a.__dict__[n] = "own " + n
    print([(n, show(getattr(a, n))) for n in names])
    print([show(x) for x in (a.get, a.getset, a.getdel, a.setonly, a.plain, a.cls, a.builtin, a.static, a.clsm, a.chained, a.bound, a.prop, a.lazy)])
b = B()
print(b.static(1), b.clsm(2), B.clsm(3), A.clsm(), B.static(), b.lazy, b.__dict__, b.bound(), b.builtin("abc"), err(b.odd), type(B.lazy).__name__)
b.getset = 1; print(b.__dict__["log"], end=" "); b.setonly = 2; print(b.__dict__["log"], end=" "); del b.getdel; print(b.__dict__["log"], end=" ")
b.plain = 3; b.get = 4; print(b.plain, b.get, err(setattr, b, "getdel", 1), err(setattr, b, "prop", 1), err(delattr, b, "prop"))
class Slots:
    __slots__ = ("s", "t")
    get, plain, getset = Get(), plain, 5
    @property
    def prop(self): return self.s
s = Slots(); s.s = 1; print(s.prop, s.get, show(s.plain), s.getset, err(lambda: s.t), err(setattr, s, "plain", 1))

# ---- errors of descriptors, and `__getattr__` after them
class Bad:
    def __get__(self, o, t=None): raise AttributeError("bad")
class Named:
    def __get__(self, o, t=None): raise AttributeError("named", name="mine", obj=5)
class Worse:
    def __get__(self, o, t=None): raise KeyError("worse")
class C:
    bad, named, worse = Bad(), Named(), Worse()
    @property
    def prop(self): raise AttributeError("in prop")
    @property
    def deep(self): return self.missing
class D(C):
    def __getattr__(self, n):
        if n == "missing": raise AttributeError("no " + n)
        return "hook " + n
c, d = C(), D()
for o in c, d:
    print([err(getattr, o, n) for n in ("bad", "named", "worse", "prop", "deep", "nothing")])
    print([err(f) for f in (lambda: o.bad, lambda: o.named, lambda: o.worse, lambda: o.prop, lambda: o.deep, lambda: o.nothing, lambda: o.missing)])
    print([getattr(o, n, "default") for n in ("bad", "named", "prop", "deep", "nothing", "missing")], [hasattr(o, n) for n in ("bad", "prop", "deep", "missing", "__class__", "__dict__")])
class Late:
    @property
    def p(self): Late.__getattr__ = lambda s, n: "late"; raise AttributeError("p")
print(err(lambda: Late().p), Late().p)

# ---- super
class Base:
    x = "Base.x"
    get, plain = Get(), plain
    def f(self, *a, **k): return ("Base.f", type(self).__name__, a, k)
    @classmethod
    def k(cls, *a): return "Base.k", cls.__name__, a
    @staticmethod
    def s(*a): return "Base.s", a
    @property
    def p(self): return "Base.p"
    def __class_getitem__(cls, i): return cls.__name__, i
    def __getattr__(self, n): return "Base hook " + n
class Mid(Base):
    x = "Mid.x"
    def f(self, *a, **k): return "Mid.f", super().f(*a, 1, **k)
    @classmethod
    def k(cls, *a): return "Mid.k", super().k(*a), super(Mid, cls).s(1), super().x, super().plain is plain, super().get, type(super().f).__name__, type(super().p).__name__
    def __new__(cls, *a): o = super().__new__(cls); o.a = a; return o
    def all(self):
        s = super()
        return s.x, s.f(1, b=2), s.k(), s.s(3), s.p, s.get, s.plain is plain, s.__class__, err(lambda: s.nothing), self.nothing, s.__self__ is self, s.__thisclass__.__name__, s.__self_class__.__name__
    def __class_getitem__(cls, i): return super().__class_getitem__(i), super(Mid, cls).__class_getitem__(i)
class Side(Base):
    def f(self, *a, **k): return "Side.f", super().f(*a, 2, **k)
class Low(Mid, Side):
    def f(self): return "Low.f", super().f(0, z=1), super(Mid, self).f(), super(Side, self).f(), Mid.f(self)
print(Low().f()); print(Mid.k(1)); print(Low.k()); print(Mid(1).all()); print(Low(7).a, Low["i"])
class Fake:
    __class__ = Mid
f = Fake.__new__(Fake)
print(err(lambda: super(Mid, f).x), err(lambda: super(Mid, f).f()), err(lambda: super(Low, f).x), err(lambda: super(Mid).x), super(Mid).__self__)
class Meta(type):
    def m(cls): return "Meta.m", cls.__name__
    def __call__(cls, *a): return "called", super().__call__(*a).a
class Meta2(Meta):
    def m(cls): return "Meta2.m", super().m()
class E(Mid, metaclass=Meta2): pass
print(E.m(), E(1, 2))
def outer():
    def __class__(self): return "method"
    return type("O", (), {"__class__": __class__})
O = outer()
class O2(O):
    def t(self): return super().__class__
print(O2().t().__name__, O2().__class__())

# ---- abstract classes
class Shape(abc.ABC):
    @abc.abstractmethod
    def area(self): ...
class Square(Shape):
    def area(self): return 4
class Duck: pass
class Pond(Mapping):
    def __getitem__(self, k): raise KeyError(k)
    def __iter__(self): return iter(())
    def __len__(self): return 0
class Proxy:
    def __init__(self, c): self.c = c
    @property
    def __class__(self): return self.c
class Hidden:
    def __getattribute__(self, n): return Square if n == "__class__" else object.__getattribute__(self, n)
objs = [[], (), {}, "", b"", 1, None, len, Duck(), Square(), Pond(), Pond, Proxy(Square), Proxy(dict), Hidden(), defaultdict(int), super(Square, Square()), sys, iter([]), range(3), collections.UserDict()]
kinds = [Shape, Square, Mapping, MutableMapping, Sequence, Iterable, Hashable, Callable, Sized]
def table(): return ["".join("01"[isinstance(o, k)] for k in kinds) for o in objs]
one = table(); print(one, one == table() == table())
Shape.register(Duck); two = table(); print([(i, x, y) for i, (x, y) in enumerate(zip(one, two)) if x != y], two == table())
Sequence.register(Duck); three = table(); print([(i, x, y) for i, (x, y) in enumerate(zip(two, three)) if x != y], three == table())
print(["".join("01"[issubclass(type(o), k)] for k in kinds) for o in objs] == table())
class EqMeta(abc.ABCMeta):
    def __eq__(cls, other): return cls.__name__[:2] == getattr(other, "__name__", "")[:2]
    def __hash__(cls): return hash(type.__getattribute__(cls, "__name__")[:2])
class Aa1(metaclass=EqMeta): pass
class Ab1(metaclass=EqMeta): pass
class Aa2(metaclass=EqMeta): pass
class Holder(abc.ABC): pass
print(isinstance(Aa1(), Holder), end=" "); Holder.register(Aa1); print(isinstance(Aa1(), Holder), isinstance(Aa2(), Holder), isinstance(Ab1(), Holder), isinstance(Aa2(), Holder))
for i in range(300):
    # classes that end while the caches know them
    t = type(f"T{i}", (Square,) if i % 2 else (), {})
    if isinstance(t(), Shape) != bool(i % 2) or isinstance(t(), Shape) != bool(i % 2): print("wrong", i)
Bare = type.__new__(abc.ABCMeta, "Bare", (), {})
print(err(isinstance, 1, Bare))

# ---- dict subclasses and factories
class Dd(defaultdict):
    def __getitem__(self, k): return "sub", super().__getitem__(k)
class Miss(dict):
    def __missing__(self, k): return "missing", k
class Set(dict):
    def __setitem__(self, k, v): super().__setitem__(k, [v])
class Quiet(dict): pass
dd = defaultdict(list); dd["a"].append(1); dd["a"].append(2); print(dd, dd["b"], len(dd), dd.get("c"), "c" in dd)
dn = defaultdict(None); print(err(lambda: dn["a"]), err(lambda: Quiet()["q"]), err(lambda: dd[[]]), Miss()["z"], Dd(int)["n"])
dn.default_factory = dict; dn["a"]["b"] = 1; dn.default_factory = set; dn["s"].add(3); dn.default_factory = lambda: 1 / 0; print(dict(dn), err(lambda: dn["zero"]), "zero" in dn)
st = Set(); st["a"] = 1; q = Quiet(); q["a"] = 1; q["a"] += 1; od = OrderedDict(); od["b"] = 1; od["a"] = 2; od["b"] = 3; print(st, q, od, od["a"], err(lambda: od["c"]))
c = collections.Counter("abca"); c["z"] += 2; print(c, c["none"])
x, y = defaultdict(list), defaultdict(list); x[1], x[1].append(2); print(x, y, list(), dict(), set(), [] is list())
sys.setrecursionlimit(200)
r = defaultdict(lambda: r[len(r)]); print(err(lambda: r["deep"])[0]); sys.setrecursionlimit(1000)

# ---- locks
l = threading.RLock()
with l:
    with l: print(l._is_owned(), l._recursion_count(), end=" ")
    print(l._recursion_count(), end=" ")
print(l._recursion_count(), err(l.release), l.acquire(False), l.acquire(True, 0.1), l.acquire(timeout=1), err(l.acquire, False, 1), err(l.acquire, True, -2), l._recursion_count())
got = []
t = threading.Thread(target=lambda: got.append((l._is_owned(), l.acquire(False), l.acquire(timeout=0.01), err(l.release)))); t.start(); t.join(); print(got)
for _ in range(3): l.release()
n = 0
def work():
    global n
    for _ in range(500):
        with l:
            with l: k = n; k += 1; n = k
ts = [threading.Thread(target=work) for _ in range(4)]
for t in ts: t.start()
for t in ts: t.join()
print(n, l._is_owned())
class NoExit:
    def __enter__(self): return self
class Ctx:
    def __init__(self): self.__enter__ = self.__exit__ = None
    def __enter__(self): return "in"
    def __exit__(self, *a): print("out", [x if x is None else type(x).__name__ for x in a], end=" "); return True
def use(m):
    with m as v: return v
print(err(use, 1), err(use, NoExit()), err(use, len), use(Ctx()), end=" ")
with Ctx() as v: raise ValueError(v)
print()

# ---- bound methods, with many arguments and defaults
class M:
    def m(self, a, b=2, *c, d=4, **e): return a, b, c, d, e
    def g(self): yield self
m = M(); f = m.m; g = m.g
print(f(1), f(1, 3), f(1, 2, 3, 4), f(1, d=5, z=6), err(f), next(g()) is m, list(map(f, [1, 2], [3, 4])), err(m.g, 1))

# ---- dicts and sets made from others stay apart from them; hashes of tuples
a = {"a": 1, "b": 2}; b = dict(a); c = dict(a, z=3); d = {**a}; e = {**a, "a": 5, **{"b": 7, "q": 8}, **collections.UserDict(u=1)}; f = {}; f.update(a)
a["a"] = "changed"; del a["b"]; b["new"] = 1; f.pop("a"); print(a, b, c, d, e, f)
big = {i: str(i) for i in range(50)}; del big[3]; x = dict(big); y = {**big}; big[3] = "last"; x[60] = 0; print(len(big), len(x), len(y), list(x)[:5], list(y)[-1], 3 in y, list(big)[-1])
o = OrderedDict(a); o.move_to_end("a"); o["n"] = 1; p = {**o}; p["n"] = 2; o2 = OrderedDict(); o2.update({"k": 1}); print(o, p, o2, defaultdict(int, big)[3], dict(o2))
print({x % 7 for x in range(100)}, sorted({v for v in ("a", "b", "a")}), err(lambda: {v for v in [[]]}), len({(i, str(i)) for i in range(300)}), {x: y for x, y in zip("ab", "cd")})
print(hash((1, 2, 3)), hash(()), hash((1,)), hash((-1, None, (2, 3))), hash((2**70, 1.5, True)), err(hash, (1, [])), {("a", 1, None): 5}[("a", 1, None)], {(1, (2, "x")): 6}[(True, (2.0, "x"))])
