# The last watched object ends, and its callback, or the program, looks at new ones: they end in their order too, first and last.
import gc, weakref
gc.disable()
out = []; keep = {}
class W: pass
def w(n, f=None):
    o = W(); keep[n] = weakref.ref(o, lambda r: (out.append(n), f and f())); return o
def nest(): x = [w("n1"), (w("n2"), {1: w("n3"), 2: w("n4")})]; del x
def later(): global held; held = [w("h1"), w("h2"), (w("h3"), w("h4"))]
for k in range(3):
    x = w("a", nest); del x; print(out); out.clear()
    x = (w("b"), w("c", later)); del x; print(out); out.clear()
    plain = [W(), (W(), [])]; del plain
    del held; print(out); out.clear()
    x = {1: w("d"), 2: w("e"), 3: [w("f"), w("g")]}; keep.clear(); del x; print(out)
    x = {1: w("d"), 2: w("e"), 3: [w("f"), w("g")]}; del x; print(out); out.clear()
