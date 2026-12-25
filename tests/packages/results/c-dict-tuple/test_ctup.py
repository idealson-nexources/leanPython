# What a function in C gave back must not keep the object: 0 for each way with CPython 3.12
import gc, weakref, ctup
class O: pass
def cls(): return type("T", (), {})
for name, make in ("instance", O), ("class", cls), ("function", lambda: (lambda: 0)):
    out = []
    for w in range(8):
        rs = []
        for _ in range(100):
            o = make(); ctup.go(o, w); rs.append(weakref.ref(o)); del o
        gc.collect(); gc.collect(); out.append(sum(r() is not None for r in rs))
    print(name, *out)
