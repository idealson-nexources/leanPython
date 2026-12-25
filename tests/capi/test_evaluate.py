import sys, gc, evaluate, traceback
def run(kind, act):
    log = []
    assert evaluate.set(kind, log)
    try: r = act()
    except BaseException as e:
        evaluate.unset()
        r = repr(e), [f.name for f in traceback.extract_tb(e.__traceback__)]
    print(kind, r, evaluate.unset())
    return log
def show(act):
    for name, *x in run(0, act): print("  ", name, *[[type(v) if callable(v) or hasattr(v, "send") else v for v in y] if isinstance(y, list) else y for y in x])

def plain(a, b=2, *c, d=4, **e):
    x = a
    return x
def outer(n):
    def inner(): return n
    n += 1
    return inner()
class Got:
    def __getitem__(self, i): return i
    @property
    def p(self): return 1
    def __repr__(self): return "Got"
def body():
    class K(Got):
        y = 1
        def m(self): return __class__
    return K().m().__name__
show(lambda: plain(1))
show(lambda: plain(1, 3, 5, d=6, z=7))
show(lambda: outer(5))
show(lambda: (Got()[3], Got().p))
show(body)
show(lambda: eval("1 + 1"))
show(lambda: exec("z = 3\nprint(z)", {"__name__": "m"}))
show(lambda: [i for i in map(plain, [1, 2])])

# generators
def gen(n):
    total = 0
    for i in range(n):
        got = yield i
        total += got or 0
    return total
def around(n):
    r = yield from gen(n)
    yield "end", r
def send():
    g = around(2)
    out = [next(g), g.send(10), g.send(20)]
    g.close()
    return out
show(lambda: list(gen(2)))
show(send)
def catches():
    try: yield 1
    except ValueError as e: yield repr(e)
def throws():
    g = catches(); next(g); r = g.throw(ValueError("in")); g.close(); return r
show(throws)
def cells(x):
    f = lambda: x
    yield f()
    x += 1
    yield f()
show(lambda: list(cells(1)))
g = gen(3); next(g)
show(lambda: (next(g), list(g)))
async def co(x): return x
async def agen():
    yield 1
    yield await co(2)
async def all_(): return [x async for x in agen()]
def drive(c):
    try: c.send(None)
    except StopIteration as e: return e.value
show(lambda: drive(all_()))

# what C does by itself, or changes
def _f(a, b=1): return a + b
def _g(a):
    try: return a + _f(a)
    finally: print("left")
for kind in range(1, 7):
    run(kind, lambda: _f(1)); run(kind, lambda: _g(1))
def _bad(a): raise ValueError(a)
for kind in range(1, 7): run(kind, lambda: _bad(1))
def deep(n): return n and deep(n - 1)
run(5, lambda: deep(300))
def forever(): return forever()
print(len(run(5, lambda: None)))
try: evaluate.set(5, []); forever()
except RecursionError as e: print("RecursionError")
finally: print(evaluate.unset())

# no reference is lost
class Obj: pass
def _h(o, p=None): return None
def _i(o): yield o
o = Obj()
for kind in (0, 1, 2, 5):
    n = sys.getrefcount(o)
    evaluate.set(kind, [])
    for i in range(50):
        try: _h(o); _h(o, p=o)
        except KeyError: pass
        if kind in (0, 5): list(_i(o))
    evaluate.set(5, []); evaluate.unset(); gc.collect()
    print(kind, sys.getrefcount(o) - n)
# finalized where the function ends
class End:
    def __del__(self): print("end")
def holds(x):
    print("in")
evaluate.set(5, [])
holds(End()); print("out")
evaluate.unset()

# where generators stand
print(gen(1).gi_frame.f_lasti, cells(1).gi_frame.f_lasti, g.gi_frame)
for v in (g := around(2)): print(v, g.gi_frame.f_lasti)
print((a := agen()).ag_frame.f_lasti)
drive(a.asend(None)); print(a.ag_frame.f_lasti)
