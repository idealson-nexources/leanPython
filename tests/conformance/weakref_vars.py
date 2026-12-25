# Weak references end with the object, also when a program still holds its `__dict__`.
import weakref, gc, copy, pickle, sys
class C:
    k = "class"
    def m(self): return self.a
class S:
    __slots__ = ("x", "__dict__", "__weakref__")
class D(C):
    def __del__(self): print("del", self.__dict__)
o = C(); r = weakref.ref(o); d = vars(o); del o; print(r() is None, d)
o = C(); r = weakref.ref(o); d = vars(o); o.__dict__ = {}; del o; print(r() is None, d)
for T in C, S, D:
    o = T(); o.a = 1; r = weakref.ref(o, lambda r: print("gone")); d = o.__dict__
    print(d, vars(o) is d, o.__dict__ is d, o.a, "k" in d, getattr(o, "k", None))
    o.b = 2; d["c"] = 3; print(o.c, d, o.__dict__ is d, hasattr(o, "zz"))
    try: o.zz
    except AttributeError as e: print(e)
    del o.a; print(d, sorted(vars(o)))
    o.a = 5; o.k = 6; print(o.k, d)
    if T is not S: print(o.m() if hasattr(T, "m") else "")
    if T is S: o.x = 9; print(o.x, d)
    d2 = copy.copy(o); print(d2.__dict__ == d, d2.__dict__ is d)
    del d; print(o.a, o.__dict__); d = o.__dict__
    for k in list(d): o.__dict__[k + "1"] = 1
    print(o.k1, len(o.__dict__), o.__dict__ is d)
    del o
    del d2; print(r() is None, d); d.clear(); print(d)
o = C(); r = weakref.ref(o); o.self = o; d = vars(o); del o; gc.collect(); print(r() is None)
d.clear(); gc.collect(); print(r() is None)
o = C(); r = weakref.ref(o); d = vars(o); d["me"] = d; d["o"] = o; del d, o; gc.collect(); print(r())
def f(): pass
r = weakref.ref(f); d = vars(f); f.a = 1; del f; print(r() is None, d)
class E(Exception): pass
e = E(); r = weakref.ref(e); d = vars(e); e.x = 1; del e; print(r() is None, d)
class L(list): pass
e = L([1]); r = weakref.ref(e); d = vars(e); e.x = 1; print(e.x, e); del e; print(r() is None, d)
class P(property): pass
def fin(*a): print("finalize", a)
o = C(); o.v = 1; r = weakref.ref(o); weakref.finalize(o, fin, o.__dict__)
del o
print("end")
o = C(); w = weakref.WeakSet([o]); it = iter(vars(o)); o.__dict__.update(q=1)
try: print(list(it))
except RuntimeError as e: print(e)
def loop(o):
    s = 0
    for i in range(1000): o.n = i; s += o.n; o.__dict__["n"] = 0; s += o.n
    return s
print(loop(o))
# in the hands of others: threads, other weak containers, `__dict__` given anew
import threading
key = C(); key.n = 0; w = weakref.WeakKeyDictionary({key: "v"}); held = key.__dict__
def work():
    for i in range(200): key.n = i; key.__dict__["t"] = i; key.t; vars(key)
ts = [threading.Thread(target=work) for _ in range(4)]
for t in ts: t.start()
for t in ts: t.join()
print(held, held is key.__dict__, len(w)); del key; print(len(w), held)
class M(dict): pass
o = C(); r = weakref.ref(o); first = vars(o); o.a = 1; o.__dict__ = M(b=2); o.c = 3
print(first, type(vars(o)).__name__, vars(o), o.b); second = vars(o); del o; print(r() is None, first, second)
o = C(); r = weakref.ref(o); first = vars(o); o.a = 1; del o.__dict__; print(first, vars(o)); o.b = 1; print(first, vars(o)); del o; print(r())
class Slots:
    __slots__ = ("x", "__dict__", "__weakref__")
o = Slots(); r = weakref.ref(o); o.x = [1]; o.y = 2; d = vars(o); print(d, o.x); o.x = 5; o.y = 6; print(d, o.x)
del o.x; print(hasattr(o, "x"), d); o.__class__ = type("Other", (), {"__slots__": ("x", "__dict__", "__weakref__")}); o.x = 7; print(o.x, o.y, d); del o; print(r(), d)
# a dict that the object had before is never written again
class Two: pass
for held in False, True:
    o = Two(); r = weakref.ref(o); o.a = 1; old = vars(o); o.__dict__ = {"z": 2}; o.v = 3; print(old, vars(o), o.v)
    if held: new = vars(o)
    o.__dict__ = old; print(vars(o) is old, o.a, hasattr(o, "z")); o.b = 4; print(old); del old; print(o.a, o.b, vars(o))
    p = Two(); p.__dict__ = o.__dict__; p.c = 5; print(o.c, vars(o) is vars(p)); del o; print(r(), vars(p), p.b); p.d = 6; print(vars(p))
    if held: print(new)
# the last statement of a function: the callback runs before the function gives up the weak reference
def last():
    o = C(); r = weakref.ref(o, lambda r: print("callback")); d = vars(o)
    del o
last(); print("end")
