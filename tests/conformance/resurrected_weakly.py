import weakref, sys, gc, threading
class Ctx:
    def __init__(s, n): s.n = n
    def __del__(s): print("ctx del", s.n)
class A:
    def __init__(s, n): s.n = n; s.c = Ctx(n)
    def __del__(s): print("del", s.n, r() is None if (r := refs.get(s.n)) else "-")
refs = {}; d = weakref.WeakValueDictionary(); out = []
def hook(f, e, a):
    if e == "call" and f.f_code is A.__del__.__code__ and not out: out.append(d.get("x")); print("got", refs["x"]() is out[0])
def run(make):
    print("==", make.__name__); out.clear(); refs.clear()
    sys.setprofile(hook)
    try: make()
    finally: sys.setprofile(None)
    print("resurrected", len(out), refs["x"]() is not None, d.get("x") is not None)
    o = out.pop(); w = weakref.ref(o, lambda r: print("w dead")); f = weakref.finalize(o, print, "fin")
    del o
    print("after", refs["x"]() is None, w() is None, list(d))
def expr(): new("x")
def new(n):
    a = A(n); d[n] = a; refs[n] = weakref.ref(a, lambda r: print("dead", n)); return a
def local(): a = new("x")
def dele():
    a = new("x"); del a
def cyc():
    a = new("x"); a.me = a; del a; gc.collect()
def inlist():
    l = [new("x")]; l.clear()
def attr():
    class B: pass
    b = B(); b.a = new("x"); del b.a; b.a = new("y"); b = None
def gen():
    def g():
        a = new("x"); yield
    i = g(); next(i); del i
def meta():
    class M(type):
        def __call__(c, *a): return super().__call__(*a)
    class C(A, metaclass=M): pass
    a = C("x"); d["x"] = a; refs["x"] = weakref.ref(a); del a
for m in expr, local, dele, inlist, attr, gen, meta: run(m)
# the lookup inside __del__ itself, and from a function that it calls
class S:
    def __del__(s):
        def look(): return w2()
        x = look(); print("in del", x is s, w2() is s); keep.append(x)
keep = []; s = S(); w2 = weakref.ref(s); del s; print(len(keep), w2() is keep[0]); keep.clear(); print(w2())
class T:
    def __del__(s): print("T", w3() is s)
t = T(); w3 = weakref.ref(t, lambda r: print("cb")); p = weakref.proxy(t); del t
