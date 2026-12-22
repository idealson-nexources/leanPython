import gc, weakref
import node
from node import Node

# objects freed at once, through C and Python containers
n = Node(); n.link = [n.exports, "x"]
print(node.count(), n.link); del n; print(node.count())
# cycles
def cycle(kind):
    n = Node()
    if kind == "self": n.link = n
    elif kind == "list": n.link = [n]
    elif kind == "dict": n.link = {"a": (1, {2: n})}
    elif kind == "object":
        class C: pass
        c = C(); c.n = n; n.link = c
    elif kind == "chain":
        first = n
        for _ in range(100): m = Node(); m.link = n; n = m
        first.link = n
    elif kind == "method": n.link = [n].append
    return weakref.ref(n)
for k in "self", "list", "dict", "object", "chain":
    r = cycle(k)
    before = node.count(), r() is None
    gc.collect(); print(k, before, node.count(), r() is None)
# what is held stays
n = Node(); n.link = [n]; keep = n.link; del n
gc.collect(); print(node.count(), keep[0].link is keep)
seen = []
w = weakref.ref(keep[0], lambda r: seen.append(r() is None))
keep.clear(); gc.collect(); print(node.count(), seen, w() is None)

n = Node(); r = weakref.ref(n); print(r() is n, weakref.getweakrefcount(n)); del n; print(r())
n = Node(); m = memoryview(n); print(n.exports, bytes(m), m.readonly, m.format, m.shape); m[0] = 90; m.release(); print(n.exports, bytes(n))
