# To let one reference go to a big object that lives on takes no longer than for a small one, also when the program has a finalizer:
# the end of a value is looked into (Release.lean) only if it ends. What an object that lives on holds is not touched.
import time

ended = []
class D:
    def __init__(self, name): self.name = name
    def __del__(self): ended.append(self.name)
class P: pass

keep = D("keep")

def made(n):
    o = P()
    o.m = {i: [i, (i, [i])] for i in range(n)}  # before the finalizers: the search would stop at the first one
    o.first = D(f"first {n}")
    o.last = D(f"last {n}")
    return o

def item_dict(o): d = {"k": o}; del d["k"]
def item_list(o): l = [o]; del l[0]
def attribute(o): e = P(); e.a = o; del e.a
def assigned(o): d = {"k": o}; d["k"] = 1
def popped(o): d = {"k": o}; d.pop("k")
def result(o): (lambda: o)()
def returned(o):
    def f(): y = o; return y
    f()
def iterated(o): next(iter([o]))
def cleared(o): l = [o, o]; l.clear()
def in_tuple(o): t = (o, 1); del t
def raised(o):
    try: raise ValueError(o)
    except ValueError: pass

def shortest(f, o):
    best = 1.0
    for _ in range(30):
        t = time.perf_counter()
        f(o)
        best = min(best, time.perf_counter() - t)
    return best

small, big = made(20), made(20000)
for f in (item_dict, item_list, attribute, assigned, popped, result, returned, iterated, cleared, in_tuple, raised):
    a, b = shortest(f, small), shortest(f, big)
    print(f.__name__, "ok" if b < 20 * a + 5e-5 else f"slow: {a * 1e6:.1f} us, {b * 1e6:.1f} us", ended, big.first.name, big.last.name, len(big.m))

# and when the last reference goes, all ends in order
d = {"k": big}
del big
print(ended)
del d["k"]
print(ended)
del small
print(ended)
