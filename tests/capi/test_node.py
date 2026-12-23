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

# operators do not ask for the buffer of an operand that has operators
x = node.Refuse()
def T(f):
    try: print(f())
    except Exception as e: print(type(e).__name__, e)
T(lambda: 2 * x); T(lambda: x * 2); T(lambda: 2.5 * x); T(lambda: False + x); T(lambda: x + x)
T(lambda: x == 1); T(lambda: 1 == x); T(lambda: x == b"a"); T(lambda: b"a" == x); T(lambda: x < 1); T(lambda: bytes(x))
T(lambda: bytearray(b"a") == x); T(lambda: b"a" + x); T(lambda: b"a" * x)
f = node.Flat(); print(bytes(f), bytearray(f), node.dirty(f), node.dirty(b"abc"), node.dirty(bytearray(b"de")), node.dirty(Node()), node.dirty(memoryview(b"xyz")[1:]))
d = {}; node.store(d); junk = [(i, str(i)) for i in range(5000)]; print([node.stored(i) for i in (0, 7, 49)], d[7])
print(node.null_capsule())
