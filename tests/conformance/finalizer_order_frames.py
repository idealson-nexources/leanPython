# The variables of a frame that something kept: a traceback, a frame object, a generator. They end from the first to the last, after what `f_locals` gave
# (`frame_dealloc`), and the frames from the innermost to the outermost. Each case is a program of its own.
import sys


class N:
    def __init__(self, n): self.n = n
    def __del__(self): print(self.n, end=" ")


def g(x): raise ValueError


def f(x):
    y = N("y")
    g(x)


CASES = r"""
### held
try: f(N("x"))
except ValueError as e: t = e.__traceback__
t = None
### heldlist
try: f(N("x"))
except ValueError as e: t = [e.__traceback__]
t = None
### framekept
try: f(N("x"))
except ValueError as e: t = e.__traceback__.tb_next.tb_frame
t = None
### raise
def f(x):
    x.n; sys._getframe().f_locals
    y = N("y")
    raise ValueError
try: f(N("x"))
except ValueError: pass
### raiselocals
def f(x):
    x.n; locals()
    y = N("y")
    raise ValueError
try: f(N("x"))
except ValueError: pass
### after
def f(x):
    y = N("y")
    locals()
    raise ValueError
try: f(N("x"))
except ValueError: pass
### three
def f(x):
    y = N("y")
    locals()
    z = N("z")
    raise ValueError
try: f(N("x"))
except ValueError: pass
### two
def f(x):
    y = N("y")
    z = N("z")
    locals()
    raise ValueError
try: f(N("x"))
except ValueError: pass
### framekeptret
def f(x):
    y = N("y"); return sys._getframe()
k = f(N("x"))
k = None
### frameheldloc
def f(x):
    y = N("y"); locals(); return sys._getframe()
k = f(N("x"))
k = None
### frameclear
def f(x):
    y = N("y"); return sys._getframe()
k = f(N("x"))
k.clear()
### pass
def f(x):
    y = N("y")
    locals()
    k = 1
    raise ValueError
try: f(N("x"))
except ValueError: pass
### callpy
def f(x):
    y = N("y")
    locals()
    g2()
    raise ValueError
def g2(): pass
try: f(N("x"))
except ValueError: pass
### zlast
def f(x):
    y = N("y")
    locals()
    z = N("z")
    raise ValueError
try: f(N("x"))
except ValueError: pass
### raisein
def f(x):
    y = N("y")
    locals()
    g(x)
try: f(N("x"))
except ValueError: pass
### threeloc
def f(x):
    y = N("y"); z = N("z")
    locals()
    w = N("w")
    raise ValueError
try: f(N("x"))
except ValueError: pass
### heldframe3
def f(x):
    y = N("y"); z = N("z"); return sys._getframe()
k = f(N("x"))
k = None
### clear3
def f(x):
    y = N("y"); z = N("z"); return sys._getframe()
k = f(N("x"))
k.clear()
### property
class P(N):
    @property
    def bad(self): raise ValueError
def f(x):
    y = N("y")
    x.bad
try: f(P("x"))
except ValueError: pass
### gate-as-is
class Gate:
    @property
    def bad(self):
        sys._getframe(1).f_locals; raise ValueError
def f(gate, x):
    y = N("y"); gate.bad
try: f(Gate(), N("x"))
except ValueError: pass
### readafter
def f(x):
    y = N("y"); raise ValueError
try: f(N("x"))
except ValueError as e: e.__traceback__.tb_next.tb_frame.f_locals
### genkept
def f(x):
    y = N("y"); locals(); yield
g = f(N("x")); next(g); g = None
### args-order
def f(x):
    locals(); y = N("y"); z = N("z"); raise ValueError
try: f(N("x"))
except ValueError: pass
### genclosed
def f(x):
    y = N("y"); z = N("z"); yield sys._getframe()
g = f(N("x")); k = next(g); g.close(); print("|", end=" "); k = None
### genclosedloc
def f(x):
    y = N("y"); locals(); z = N("z"); yield sys._getframe()
g = f(N("x")); k = next(g); g.close(); g = None; print("|", end=" "); k = None
### genframeonly
def f(x):
    y = N("y"); z = N("z"); yield sys._getframe()
g = f(N("x")); k = next(g); g = None; print("|", end=" "); k = None
### genraise
def f(x):
    y = N("y"); locals(); yield; raise ValueError
g = f(N("x")); next(g)
try: next(g)
except ValueError: pass
### deleted
def f(x):
    y = N("y"); z = N("z"); locals(); del y; print("|", end=" "); raise ValueError
try: f(N("x"))
except ValueError: pass
### deletedret
def f(x):
    y = N("y"); z = N("z"); locals(); del y; print("|", end=" ")
f(N("x"))
### deletedread
def f(x):
    y = N("y"); z = N("z"); locals(); del y; locals(); print("|", end=" "); raise ValueError
try: f(N("x"))
except ValueError: pass
### classbody
try:
    class C:
        x = N("x"); y = N("y"); raise ValueError
except ValueError: pass
### classbodycell
try:
    class C:
        x = N("x"); y = N("y")
        def m(self): return __class__
        locals(); raise ValueError
except ValueError: pass
### classframe
class C:
    x = N("x"); y = N("y"); f = sys._getframe()
k = C.f; del C.f; import gc; C = None; gc.collect(); print("|", end=" "); k = None
### classinfun
def f(x):
    y = N("y")
    class C:
        a = N("a"); b = N("b"); raise ValueError
try: f(N("x"))
except ValueError: pass
### execns
try: exec("a = N('a'); b = N('b'); raise ValueError", globals(), {})
except ValueError: pass
### weakcb
import weakref
class W: pass
R = []
def mk(n):
    w = W(); R.append(weakref.ref(w, lambda r: print(n, end=" "))); return w
def f(x):
    y = mk("y"); z = mk("z"); locals(); raise ValueError
try: f(mk("x"))
except ValueError: pass
### weakframe
import weakref
class W: pass
R = []
def mk(n):
    w = W(); R.append(weakref.ref(w, lambda r: print(n, end=" "))); return w
def f(x):
    y = mk("y"); z = mk("z"); return sys._getframe()
k = f(mk("x")); k = None
k = f(mk("x")); k.clear(); print("|", end=" ")
k = f(mk("x")); k.f_locals; k = None
### tbinlist
def h(x):
    y = N("y2"); raise ValueError
def f(x):
    y = N("y"); h(N("x2"))
try: f(N("x"))
except ValueError as e: k = [N("a"), e.__traceback__, N("b")]
k = None
### framesinlist
def f(x):
    y = N("y"); locals(); return [sys._getframe(), N("last")]
k = f(N("x")); k = None
### framechain
def h(x):
    y = N("y2"); return sys._getframe()
def f(x):
    y = N("y"); return h(N("x2"))
k = f(N("x")); print("|", end=" "); k = None
### clearloc
def f(x):
    y = N("y"); z = N("z"); locals(); return sys._getframe()
k = f(N("x")); k.clear(); print("|", end=" "); k = None
### frameset
def f(x):
    y = N("y"); sys._getframe().f_trace = N("t"); locals(); return sys._getframe()
k = f(N("x")); k = None
### clearset
def f(x):
    y = N("y"); sys._getframe().f_trace = N("t"); return sys._getframe()
k = f(N("x")); k.clear(); print("|", end=" "); k = None
### cellvars
def f(x):
    y = N("y"); z = N("z")
    def g3(): return x, z
    locals(); raise ValueError
try: f(N("x"))
except ValueError: pass
### extra
def f(x):
    y = N("y"); locals()["w"] = N("w"); z = N("z"); raise ValueError
try: f(N("x"))
except ValueError: pass
### extraret
def f(x):
    y = N("y"); locals()["w"] = N("w"); z = N("z")
f(N("x"))
### asyncgen
async def f(x):
    y = N("y"); locals(); z = N("z"); raise ValueError
try: f(N("x")).send(None)
except ValueError: pass
"""

for case in CASES.split("### ")[1:]:
    name, _, text = case.partition("\n")
    print(name, end=": ")
    space = dict(N=N, f=f, g=g, sys=sys, __name__=name)
    exec(compile(text, name, "exec"), space)
    print("| end", end=" ")
    space.clear()
    print()
