"""What `gc.collect()` counts and what `gc.DEBUG_SAVEALL` keeps, for one cycle of each kind. Run it with both interpreters and compare."""
import gc, collections
class D(dict): pass
class DS(dict): __slots__ = ("me",)
class L(list): pass
class S(set): pass
class T(tuple): pass
class N: pass
class NS: __slots__ = ("me", "x")
class F(frozenset): pass
class DQ(collections.deque): pass
class E(Exception): pass
def attr(c, *a):
    def f(): x = c(*a); x.me = x
    return f
def lam():
    def f(): return f
def cls():
    class C: pass
def dd(): d = collections.defaultdict(set); d[1].add(NS()); d[2] = d
def od(): d = collections.OrderedDict(); d[1] = d
def d(): d = {}; d[1] = d
def l(): l = []; l.append(l)
def ds(): x = DS(); x[1] = x
def lru():
    import functools
    f = functools.lru_cache(lambda: 0); f.me = f
def gen():
    def g(): yield h
    h = g(); next(h)
def dq(): d = collections.deque(); d.append(d)
def itr(): l = [1]; l.append(iter(l))
def bm(): x = N(); x.f = N.__init__.__get__(x)
def slot():  x = NS(); x.me = x; x.x = {1: x}
def inner(): x = NS(); x.me = x; x.x = D(a=[x])
def inner2(): x = NS(); x.me = x; x.x = S([x])
def inner3(): x = NS(); x.me = x; x.x = F([x])
def inner4(): x = NS(); x.me = x; x.x = collections.defaultdict(None, {1: x})
def inner5(): x = NS(); x.me = x; x.x = collections.OrderedDict({1: x})
def inner6(): x = NS(); x.me = x; x.x = DS({1: x})
cases = dict(D=attr(D), L=attr(L), S=attr(S), T=attr(T), N=attr(N), NS=attr(NS), F=attr(F), DQ=attr(DQ), E=attr(E, 1), lam=lam, cls=cls, dd=dd, od=od, d=d, l=l, ds=ds, lru=lru, gen=gen, dq=dq, itr=itr, bm=bm, slot=slot, inner=inner, inner2=inner2, inner3=inner3, inner4=inner4, inner5=inner5, inner6=inner6)
for k, f in cases.items():
    f(); gc.collect(); gc.collect()
    f(); n = gc.collect()
    gc.set_debug(gc.DEBUG_SAVEALL); f(); gc.collect(); gc.set_debug(0)
    c = collections.Counter(type(x).__name__ for x in gc.garbage); gc.garbage.clear()
    print(k, n, sum(c.values()), *sorted(f"{a}:{b}" for a, b in c.items()))
