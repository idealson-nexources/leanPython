# What is remembered of the attributes of classes (CPython's type cache, `attrOp` in VM/Value.lean) follows every change, whoever makes it.
import ctypes, gc, sys, threading
from ctypes import py_object, pythonapi
sys.setswitchinterval(1e-4)
def get(o, n="x"): return getattr(o, n, "-")

# ---- names that come, change and go along the MRO
class A: x = 1
class B(A): pass
class C(B): pass
o = C()
seen = [o.x]
B.x = 2; seen.append(o.x)
C.x = 3; seen.append(o.x)
del C.x; seen.append(o.x)
del B.x; seen.append(o.x)
A.x = 9; seen.append(o.x)
del A.x; seen.append(get(o))
A.x = 5; seen.append(o.x)
type.__setattr__(B, "x", 6); seen.append(o.x)
type.__delattr__(B, "x"); seen.append(o.x)
print(seen)

# ---- the bases
class D: x = "D"; y = "Dy"
for _ in range(3):
    print(get(o), get(o, "y"), end=" ")
    B.__bases__ = (D,); print(o.x, o.y, C.x, C.y, end=" ")
    B.__bases__ = (A, D); print(o.x, o.y, end=" ")
    B.__bases__ = (D, A); print(o.x, end=" ")
    B.__bases__ = (A,); print(get(o), get(o, "y"))
class Odd(type):
    fail = False
    def mro(cls):
        if cls.fail: raise ValueError("no mro")
        return type.mro(cls)
class U: u = "U"
class V: u = "V"
class W(U, metaclass=Odd): pass
class X(W): pass
print(X().u, end=" ")
X.fail = True
try: W.__bases__ = (V,)
except ValueError as e: print(e, end=" ")
print(X().u, W().u, [c.__name__ for c in X.__mro__], end=" ")
X.fail = False
W.__bases__ = (V,)
print(X().u, W().u)

# ---- the class of an instance
class E: x = "E"
class F(E):
    def m(self): return "F.m"
class G(E):
    x = "G"
    def m(self): return "G.m"
e = F()
for c in F, G, E, F, G:
    e.__class__ = c
    print(e.x, e.m() if hasattr(e, "m") else "-", get(e, "m") != "-", end=" ")
print()

# ---- methods, `super`, special methods
class P:
    def f(self): return "P"
class Q(P): pass
class R(Q):
    def f(self): return "R" + super().f()
    @classmethod
    def k(cls): return "Rk"
class T(R):
    @classmethod
    def k(cls): return "T" + super().k()
r = T()
out = [r.f(), T.k()]
Q.f = lambda self: "Q"; out.append(r.f())
R.k = classmethod(lambda cls: "new " + cls.__name__); out.append(T.k())
del Q.f; out.append(r.f())
Q.__bases__ = (type("P2", (P,), {"f": lambda self: "P2" + super(P2, self).f()}),); P2 = Q.__base__; out.append(r.f())
print(out)
class S1: pass
class S2(S1): pass
s = S2()
out = [bool(s)]
S1.__bool__ = lambda self: False; out.append(bool(s))
S2.__bool__ = lambda self: True; out.append(bool(s))
del S2.__bool__, S1.__bool__
S2.__len__ = lambda self: 0; out.append(bool(s)); del S2.__len__; out.append(bool(s))
S1.__call__ = lambda self: "called"; out.append(s())
S1.__getattr__ = lambda self, n: n * 2; out.append(s.ab); del S1.__getattr__; out.append(get(s, "ab"))
S1.__getattribute__ = lambda self, n: "all"; out.append(s.zork); del S1.__getattribute__; out.append(get(s, "zork"))
S1.p = property(lambda self: "prop"); out.append(s.p); s.__dict__["p"] = "own"; out.append(s.p); S1.p = 0; out.append(s.p); del s.p; out.append(s.p)
print(out)

# ---- the dict itself, written behind the back of `type.__setattr__`
class Mapping(ctypes.Structure): _fields_ = [("_", 2 * ctypes.c_void_p), ("mapping", py_object)]
class Thief:
    def __eq__(self, d): self.d = d; return True
    def __ror__(self, d): self.d = d; return self
def by_ctypes(c): return Mapping.from_address(id(v := c.__dict__)).mapping
def by_gc(c): return next(d for d in gc.get_referents(c) if type(d) is dict and "__module__" in d)
def by_view(c): return gc.get_referents(c.__dict__)[0]
def by_eq(c): t = Thief(); c.__dict__ == t; return t.d
def by_or(c): return (c.__dict__ | Thief()).d
ways = {
    "set": lambda d, n, v: d.__setitem__(n, v), "setdefault": lambda d, n, v: d.setdefault(n, v), "update": lambda d, n, v: d.update({n: v}),
    "update kw": lambda d, n, v: d.update(**{n: v}), "ior": lambda d, n, v: d.__ior__([(n, v)]), "dict.update": lambda d, n, v: dict.update(d, {n: v}),
    "exec": lambda d, n, v: exec(f"{n} = {v!r}", {}, d), "C": lambda d, n, v: pythonapi.PyDict_SetItem(py_object(d), py_object(n), py_object(v)),
    "C text": lambda d, n, v: pythonapi.PyDict_SetItemString(py_object(d), n.encode(), py_object(v))}
for way in by_ctypes, by_gc, by_view, by_eq, by_or:
    class Below: x = "below"
    class Mid(Below): pass
    class Top(Mid): pass
    t = Top(); d = way(Mid); out = []
    for k, (name, put) in enumerate(ways.items()):
        # `x` has been found below, `n` nowhere
        n = f"n{k}"; out.append((t.x, get(t, n)))
        put(d, "x", k); put(d, n, name); pythonapi.PyType_Modified(py_object(Mid)); out.append((t.x, get(t, n)))
        for take in (d.pop, d.__delitem__)[k % 2], : take("x"); take(n)
        pythonapi.PyType_Modified(py_object(Mid))
    out.append((t.x, get(t, n)))
    # until its table grows and shrinks
    for k in range(200): d[f"m{k}"] = k
    pythonapi.PyType_Modified(py_object(Mid))
    out.append(sum(getattr(t, f"m{k}") for k in range(200)))
    for k in range(0, 200, 3): del d[f"m{k}"]
    pythonapi.PyType_Modified(py_object(Mid))
    out.append(sum(getattr(t, f"m{k}", 0) for k in range(200)))
    print(way.__name__, d is way(Mid), out[:4], out[4:] == [(("below", "-"), (k, n))[i] for k, n in list(enumerate(ways))[2:] for i in (0, 1)] + out[-3:], out[-3:])

# ---- a class with its own MRO, and one whose MRO is not there yet
class M(type):
    asked = []
    def mro(cls):
        cls.asked.append((cls.__name__, cls.__dict__.get("own"), cls.__mro__ is None or len(cls.__mro__)))
        l = type.mro(cls)
        return l[:1] + [Extra] + l[1:] if "extra" in cls.__dict__ else l
class Extra: x = "extra"
class N(metaclass=M): own = "N"; x = "N"
class N2(N): own = "N2"; extra = True
class N3(N): own = "N3"
print(N2().x, N3().x, N2.x, M.asked)
M.z = "meta"; print(N2.z, get(N2(), "z"), end=" "); N.z = "class"; print(N2.z, N2().z, end=" "); del N.z; print(N2.z)
N.z = "class"; M.z = property(lambda cls: "data " + cls.__name__); print(N2.z, N2().z)
class M2(M): z = "M2"
N3.__class__ = M2; print(N3.z, N2.z)

# ---- classes that end, others at their addresses, with an instance or none
def make(i):
    class X0:
        if i % 3 == 0: v = i
        elif i % 3 == 1: w = i
    class Y0(X0):
        if i % 5 == 0: v = "Y"
        def sup(self): return get(super(), "v")
    y = Y0()
    first = get(y, "v"), get(y, "w"), y.sup(), get(Y0, "v")
    X0.v = -i
    return *first, y.v, y.sup()
def expected(i):
    v, w = (i if i % 3 == 0 else "-"), (i if i % 3 == 1 else "-")
    mine = "Y" if i % 5 == 0 else v
    return mine, w, v, mine, "Y" if i % 5 == 0 else -i, -i
print([i for i in range(2000) if make(i) != expected(i)])

# ---- keys that are not exactly text, and names added while the class is made
class Text(str): pass
class Same:
    def __hash__(self): return hash("odd")
    def __eq__(self, other): return other == "odd"
K = type("K", (), {Text("q"): 1})
k = K(); print(k.q, K.q, end=" ")
K.q = 2; print(k.q, k.q)
class Names:
    def __set_name__(self, owner, n): setattr(owner, "added_" + n, get(owner, "added_" + n)); setattr(owner, "added_" + n, n)
    def __init_subclass__(cls, **kw): cls.sub = get(cls, "sub"), len(cls.__mro__)
class L1(Names): n = Names()
class L2(L1): m = Names()
print(L1.added_n, L2.added_n, L2.added_m, L1.sub, L2.sub)

# ---- threads: one changes the classes, the others look
class Shared: a = 0
class Shared2(Shared): pass
bad = []; stop = False
def look():
    o = Shared2(); last = 0
    while not stop:
        n = o.a
        if n < last: bad.append((last, n))
        last = n
        if get(o, "never") != "-": bad.append("never")
ts = [threading.Thread(target=look) for _ in range(3)]
for t in ts: t.start()
for i in range(1, 3000):
    # the greater value first in the subclass, then below it
    if i % 2: Shared2.a = i
    else: Shared.a = i; del Shared2.a
stop = True
for t in ts: t.join()
print(bad[:5], Shared2().a)

# ---- interpreters: each has its classes, built-in ones are common
import _xxsubinterpreters as interps
code = """
class A:
    x = "%s"
class B(A): pass
b = B()
def show(*more): print(b.x, getattr(b, "y", "-"), getattr("", "zork", "-"), getattr(1, "real"), *more, flush=True)
show()
"""
sys.stdout.flush()
two = [interps.create() for _ in range(2)]
for i, t in enumerate(two): interps.run_string(t, code % f"in {i}")
for _ in range(2):
    interps.run_string(two[0], "A.y = 'first'; show()")
    interps.run_string(two[1], "B.x = 'own'; show()")
    print(o.x, get(o, "y"), get("", "zork"), flush=True)
    interps.run_string(two[0], "del A.y; show()")
    interps.run_string(two[1], "del B.x; show()")
for t in two: interps.destroy(t)
print(o.x)
