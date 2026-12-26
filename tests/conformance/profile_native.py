import sqlite3, sys, os, gc, tempfile, weakref
ev = []
def h(f, e, a):
    if e.startswith("c_"): ev.append((e, f.f_code.co_name, getattr(a, "__name__", None), type(getattr(a, "__self__", None)).__name__))
class C(sqlite3.Connection):
    def close(s): super().close(); print("closed")
    def __del__(s): s.close()
class D(sqlite3.Connection):
    def close(s): sqlite3.Connection.close(s)
for K in C, D:
    c = sqlite3.connect(":memory:", factory=K); sys.setprofile(h); c.close(); sys.setprofile(None); print(ev); ev.clear()
class R:
    def __init__(s): s.c = sqlite3.connect(":memory:", factory=C); s.t = s.c.execute("select 1")
    def __del__(s): s.c.close()
r = R(); sys.setprofile(h); del r; sys.setprofile(None); print(ev); ev.clear()
sys.setprofile(h); list.append([], 1); str.upper("a"); dict.get({}, 1); object.__repr__(1); int.__add__(1, 2); super(C, C); "a".upper(); [].append(1); len([]); int("1"); dict.fromkeys([]); sys.setprofile(None); print(ev); ev.clear()
sys.setprofile(h)
try: str.upper()
except TypeError: pass
try: list.append(1, 2)
except TypeError: pass
try: list.pop([])
except IndexError: pass
sys.setprofile(None); print(ev)
