# What only exceptions, tracebacks and frames hold: `gc.get_referents`, and finalizers at the end of the program.
import gc
class V: pass
def f(): v = V(); raise KeyError
try: f()
except KeyError as e: x = e
t = x.__traceback__
def n(o): return sorted(type(k).__name__ for k in gc.get_referents(o) if type(k).__name__ != 'function')
print(n(x), n(t), n(t.tb_next), n(t.tb_next.tb_frame), n(t.tb_frame))
def g():
    v = V(); yield 1
a = g(); next(a); print(n(a), n(a.gi_frame))
del x, t, a
class V:
    def __init__(s, n): s.n = n
    def __del__(s): print("del", s.n, end=" ")
l = [V(1)]; l.append(l)
x = [V(2)]; x.append(x); del x
def f(): v = V(3); raise KeyError
try: f()
except KeyError as e: x = e
def g(y): v = V(4); y.append(y); raise y[0]
try: g([x])
except KeyError as e: pass
