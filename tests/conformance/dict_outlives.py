import weakref, sys
class L:
    def __del__(s):
        print("del"); 
        if mode & 1: keep.append(s.__dict__)
        if mode & 2: s.me = keep
        if mode & 4: out.append(s)
        if mode & 8: out.append(r())
        if mode & 16: keep.append(s.__dict__)
for mode in 4, 8, 5, 9, 20, 24, 7, 11, 22, 26:
  for early in 0, 1:
    keep = []; out = []; w = []
    o = L(); o.a = 1
    if early: r = weakref.ref(o, lambda r: w.append(1))
    elif mode & 8: continue
    del o; o = out.pop(); 
    if not early: r = weakref.ref(o, lambda r: w.append(1))
    o.b = 2
    del o; print(mode, early, r(), w, [sorted(k) for k in keep])

import weakref, sys
class P: pass
a = P(); a.x = 1; r = weakref.ref(a); b = r(); k = b.__dict__; del a, b; print(r(), k)
a = P(); a.x = 1; r = weakref.ref(a); b = r(); k = b.__dict__; del a; b.y = 1; print(r() is b, k); del b; print(r(), k)
class L:
    def __del__(s):
        if mode & 1: o = r(); 
        if mode & 2: out.append(r())
        if mode & 4: keep.append(s.__dict__)
        if mode & 8: keep.append(r().__dict__)
        if mode & 16: out.append(s)
for mode in 4, 5, 6, 8, 9, 10, 20, 21, 24:
    keep = []; out = []; o = None; r = lambda: None
    o = L(); o.a = 1; r = weakref.ref(o); m = mode; del o; print(mode, len(out), r() is None, end=" "); mode = 0; out.clear(); print(r() is None, keep)

import weakref, sys
from functools import partial
class H:
    __slots__ = ("state", "__weakref__")
cache = weakref.WeakValueDictionary(); live = weakref.WeakValueDictionary(); pend = set()
def final(holder, cls, r):
    pend.discard(r); h = holder()
    if h is None or h.state is None: print("no state"); return
    st = h.state; h.state = None
    o = object.__new__(cls); o.__dict__ = st; del o
class L:
    def __init__(s, n): s.n = n; live[id(s)] = s
    def __del__(s):
        if s.__dict__.get("key") is not None and cache.get(s.key) is s:
            print("defer", s.n); h = H(); h.state = s.__dict__; s._h = h
            pend.add(weakref.ref(s, partial(final, weakref.ref(h), type(s))))
        else: print("release", s.n, sorted(k for k in s.__dict__ if k != "_h"))
def make(n):
    if (o := cache.get(n)) is None: o = L(n); cache[n] = o; o.key = n
    return o
make("a"); print("1", len(pend), len(cache), len(live))
a = make("b"); a.x = 1; del a; print("2", len(pend), len(cache), len(live))
out = []
def hook(f, e, arg):
    if e == "call" and f.f_code is L.__del__.__code__ and not out: out.append(make("c")); out[0].got = 1
sys.setprofile(hook)
try: make("c")
finally: sys.setprofile(None)
print("3", len(pend), len(cache), len(out)); o = out.pop(); print(o.got, make("c") is o); del o; print("4", len(pend), len(cache), len(live))
class M:
    def __del__(s): keep.append(s.__dict__); w.append(weakref.ref(s, lambda r: print("cb", keep[0]["v"])))
keep = []; w = []; m = M(); m.v = 5; del m; print("5", w[0](), keep)
m = M(); keep.clear(); r = weakref.ref(m, lambda r: print("r", keep)); m.v = 6; del m; print("6", w[1](), r(), keep)
