# Keyword arguments from mappings: many of them, repeated ones, mappings that are no dict, and time in proportion to their number.
import time
def f(*a, **k): return len(a), len(k), next(iter(k), None), next(reversed(k), None)
big = {f"k{i}": i for i in range(20000)}
t = time.perf_counter(); print(f(**big), f(**big, z=1), f(a=1, **big), f(**big, **{"other": 1}), f(**{"x": 1}, **big), len(dict(**big)), len(dict(big, **big)))
print(time.perf_counter() - t < 5)
def err(g):
    try: print(g())
    except TypeError as e: print("TypeError", str(e).replace("__main__.", ""))
two = {f"k{i}": i for i in range(19999, 30000)}
err(lambda: f(**big, **two)); err(lambda: f(k5=1, **big)); err(lambda: f(**{"a": 1}, **{"b": 1, "a": 2})); err(lambda: f(**{"a": 1}, a=2))
err(lambda: f(**{f"s{i}": 0 for i in range(40)}, **{f"s{i}": 0 for i in range(39, 80)}))
class M:
    def __init__(self, *k): self.k = k
    def keys(self): return iter(self.k)
    def __getitem__(self, k): return k * 2
err(lambda: f(**M("a", "b"))); err(lambda: f(**M("a", "b", "a"))); err(lambda: f(**M(*[f"k{i}" for i in range(50)] * 2))); err(lambda: f(c=1, **M("a", "c")))
err(lambda: f(**M(*[f"k{i}" for i in range(50)]), **M(*[f"k{i}" for i in range(49, 99)]))); err(lambda: f(**{1: 2})); err(lambda: f(**{"a": 1, 1: 2}))
class D(dict): pass
class S(str): pass
err(lambda: f(**D(a=1), **D(b=1))); err(lambda: f(**D(a=1), **D(a=1))); err(lambda: f(**{S("a"): 1}, **{"a": 2})); err(lambda: f(**3)); err(lambda: f(**{}, **{}))
class C: 
    def __init_subclass__(cls, **k): print(k)
class E(C, **{"p": 1}, q=2): pass
try:
    class G(C, **{"p": 1}, p=2): pass
except TypeError as e: print(e)

# keywords that cannot be given, also in code that is traced, which runs in another way
import sys
def named(**k): return k
def refused():
    for call in (lambda: named(**{1: 3}, **{1: 5}), lambda: named(**{1: 3}), lambda: named(**{"a": 1}, **{"a": 2}), lambda: named(a=1, **{2: 3})):
        try: call()
        except TypeError as e: print(e)
refused(); sys.settrace(lambda *a: None); refused(); sys.settrace(None)
