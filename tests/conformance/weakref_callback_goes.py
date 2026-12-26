# what the callback of a weak reference holds goes with the reference, not with the object it is about
import gc, sys, weakref
gc.disable()
class C:
    def __init__(self, n="c"): self.n = n
    def __del__(self): print("end of", self.n)
class Call:
    def __init__(self, k): self.k = k
    def __call__(self, r): print("called", self.k.n, r() is None, type(r).__name__, r.__callback__)
class Sub(weakref.ref):
    __slots__ = "a", "b"
class Dict(weakref.ref): pass
o = C("object")
def go(kind):
    k = C("held by the callback")
    def callback(r, k=k): pass
    r = kind(o, callback)
    print(r.__callback__ is callback, r() is o)
    return weakref.ref(k)
for kind in weakref.ref, weakref.proxy, Sub, Dict: 
    if kind is weakref.proxy:
        w = C("p"); q = weakref.proxy(o, lambda r, w=w: None); del w, q; continue
    print(kind.__name__, go(kind)() is None)
r = Sub(o, Call(C("k1"))); r.a = 1; r.b = C("slot"); print(r.a, r.b.n, r.__callback__.k.n); r.a = 2; del r.b; print(hasattr(r, "b"), r.a)
d = Dict(o, Call(C("k2"))); d.x = 5; print(vars(d)); v = vars(d); v["y"] = 6; print(d.y, d.__callback__.k.n)
n = weakref.ref(o); print(n.__callback__, n is weakref.ref(o)); d2 = Dict(o); print(d2.__callback__)
print(weakref.getweakrefcount(o), len(gc.get_referents(d)) > 0, any(isinstance(x, Call) for x in gc.get_referents(r)))
del o; print("gone", r(), d(), r.__callback__, d.__callback__, r.a, d.x)
del r, d, v; print("references gone")
s = {}; a = C("key"); wk = weakref.WeakKeyDictionary(); wk[a] = C("value"); del a; print(len(wk))
f = weakref.finalize(C("f"), print, "finalize"); print(f.alive)
x = C("cycle"); x.me = x; x.r = weakref.ref(x, lambda r: print("never")); del x; print(gc.collect() > 0)
y = C("cycle 2"); y.me = y; z = weakref.ref(y, lambda r: print("told of the cycle")); del y; gc.collect(); print(z())
print(Sub.__basicsize__ - weakref.ref.__basicsize__, sys.getsizeof(z) > 0, Sub.__slots__)
try: import pickle; pickle.dumps(z)
except TypeError as e: print(e)
import copy; print(copy.copy(z) is z)
