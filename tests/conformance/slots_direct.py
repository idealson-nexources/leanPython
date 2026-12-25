# Slots, attributes and names that are read and written the short way, in the cases where the short way must give up.
import sys

class A:
    __slots__ = ("x", "y")
class B(A):
    __slots__ = ("z",)
class Other:
    __slots__ = ("x",)
class D(A): pass

def tell(f, *a):
    try: r = f(*a)
    except Exception as e: r = f"{type(e).__name__}: {e}"
    print(r)

def get(o): return o.x
def put(o, v): o.x = v; return o.x
def drop(o): del o.x

a, b, d = A(), B(), D()
for o in a, b, d:
    tell(get, o); tell(drop, o); tell(put, o, 1); tell(put, o, [2]); tell(get, o); tell(drop, o); tell(get, o); tell(put, o, None)
# the descriptor of another class
class Thief: pass
Thief.x = A.x
t = Thief(); tell(get, t); tell(put, t, 1); t.__dict__["x"] = 5; tell(get, t)
class Sub(A): pass
Sub.x = B.z; s = Sub(); tell(get, s); tell(put, s, 1)
# the class changes, or the slot is hidden
b.z = 3; b.x = "b"
class E(A): __slots__ = ("z",)
b.__class__ = E; tell(get, b); print(b.z)
class Hidden(A):
    x = property(lambda self: "property", lambda self, v: print("set", v))
h = Hidden(); tell(get, h); tell(put, h, 9); A.x.__set__(h, 8); print(A.x.__get__(h)); tell(get, h)
class Asked(A):
    def __getattribute__(self, n): return "asked " + n
    def __setattr__(self, n, v): print("setattr", n, v)
q = Asked(); tell(get, q); tell(put, q, 1)
# what a slot or a name held ends when it is written, and may look at the object
class End:
    def __init__(self, n): self.n = n
    def __del__(self): x = getattr(a, "x", "nothing"); print("end", self.n, x.n if isinstance(x, End) else x)
a.x = End(1); a.x = End(2); a.x = 3
class P: pass
p = P(); p.v = End(3); p.v = End(4); p.v = 0
name = End(5); name = End(6); name = 0
# a dict that somebody else goes through, or has a copy of
p.w = 1; c = dict(p.__dict__); i = iter(p.__dict__.items()); p.w = 2; print(c["w"], p.w, sorted(i, key=str))
# one argument, two arguments
class L:
    def __init__(self, n): self.n = n
    def __len__(self): return self.n
class Meta(type):
    def __instancecheck__(cls, o): return o == 3
class M(metaclass=Meta): pass
for o in "é€", b"ab", [1], (1, 2), {1: 2}, {3}, frozenset(), range(5), L(4), {}.keys(), {1: 2}.items(): tell(len, o)
for o in 5, None, L(-1), L("x"), L(2 ** 70): tell(lambda: len(o))
for c in int, M, (str, (M, bytes)), int | str, 5, (int, 5): tell(lambda: isinstance(3, c)); tell(lambda: isinstance("", c))
len_, len = len, lambda o: "mine"; print(len([]), len_([])); del len; print(len([]))
# calls: more and fewer variables than fit in a block that is used again, defaults, recursion, frames that are kept
def many(a, b, c, d, e, f, g, h, i, j, k, l, m, n): o = a + n; p = o + m; return [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p]
print(many(*range(14))); print(many(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13))
def fact(n): return 1 if n < 2 else n * fact(n - 1)
print(fact(30), [fact(i) for i in range(9)])
def kept(n):
    v = [n]
    return sys._getframe()
fs = [kept(i) for i in range(200)]; print(sum(f.f_locals["v"][0] for f in fs), fs[7].f_back is sys._getframe(), fs[9].f_locals)
def deep(n):
    if n: return deep(n - 1)
    raise ValueError("deep")
for k in range(3):
    try: deep(100)
    except ValueError as e:
        tb = e.__traceback__; n = 0
        while tb: n += 1; tb = tb.tb_next
        print(n)
def end(x):
    if x: return
    for i in range(3):
        if i == 2: return i
print(end(0), end(1)); tell(fact); tell(fact, 1, 2)
def closed(n):
    def g(): nonlocal n; n += 1; return n
    return g
g = closed(5); print(g(), g(), g())
