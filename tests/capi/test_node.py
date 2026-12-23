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
for k in "self", "list", "dict", "object", "chain", "method":
    r = cycle(k)
    before = node.count(), r() is None
    gc.collect(); print(k, before, node.count(), r() is None)
class L(list):
    def end(self): pass
def held(kind):
    n = node.Held(); l = L([(1, n), "x"])
    if kind == "list": n.link = l
    elif kind == "method": n.link = l.end
    elif kind == "both": n.link = l.end; m = node.Held(); m.link = l; l.append(m)
    elif kind == "append": n.link = l.append
    elif kind == "function": n.link = lambda x=l: n
    elif kind == "weak": n.link = weakref.ref(L, lambda r: l)
    elif kind == "property": n.link = property(l.append)
    elif kind == "generator": n.link = (y for y in l)
    return weakref.ref(n)
for k in "list", "method", "both", "append", "function", "weak", "property", "generator":
    r = held(k); before = node.count(), r() is None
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
# `sq_concat` is not `nb_add`; a function bound to an object is named after its class
import operator
T(lambda: x + x); T(lambda: operator.concat(x, x)); T(lambda: operator.iconcat(x, x))
for s in x, node, 3: f = node.function(s); print(f.__qualname__, f.__module__, f() is s); T(lambda: f(1)); T(lambda: f(a=1))
# the documentation of a slot begins with its signature
import inspect
for f in vars(node.Refuse)["__add__"], vars(Node)["__new__"]: print(inspect.signature(f), f.__text_signature__, f.__doc__)
# `__buffer__` calls the slot
n = Node(); m = n.__buffer__(0); print(n.exports, bytes(m), m.obj is n)
for v in 3, memoryview(b"a"), m, m: T(lambda: n.__release_buffer__(v)); print(n.exports)
T(lambda: Node.__buffer__(n)); T(lambda: n.__buffer__("a")); T(lambda: n.__buffer__(1 << 40)); T(lambda: n.__buffer__(1 << 70)); T(lambda: Node.__buffer__(3, 0))
# one that says that it is not to be collected keeps what it reaches
class C: pass
def busy():
    n = node.Busy(); n.link = c = C(); c.n = [n]
    return weakref.ref(n), weakref.ref(c)
n = c = m = None; gc.collect(); start = node.count()
node.set_busy(True); r = busy(); gc.collect(); gc.collect(); print(node.count() - start, r[0]() is r[1]().n[0])
node.set_busy(False); gc.collect(); print(node.count() - start, r[0](), r[1]())
# a weak reference lasts as long as the object that only C holds
n = Node(); n.link = node.Managed(); r = weakref.ref(n.link); print(r() is n.link, weakref.getweakrefcount(n.link)); gc.collect(); print(type(r()))
n.link = None; print(r())
# a class in Python keeps its attributes where the C code of its base looks for them
class Sub(node.Own): pass
class Two(node.Own):
    __slots__ = ("slot",)
for c in node.Own, Sub, Two:
    o = c(); o.first = 1; o.__dict__["second"] = 2; r = weakref.ref(o)
    print(c.__name__, o.__dict__ is o.__dict__, o.first, o.second, o.__dict__, r() is o); del o; print(r())
# a class of C based on `weakref.ref`
class Low(node.Valued): pass
start = node.count(); ends = []
def ended(r): ends.append((type(r).__name__, r.value, r()))
for c in node.Valued, Low:
    for make in C, node.Own, Node, set:
        target = make(); r = c(target, ended); r.value = [c.__name__]; s = c(target); plain = weakref.ref(target)
        print(r() is target, s() is target, r is s, r == s == plain, repr(r)[:12], r.__callback__ is ended, s.__callback__, s.value, isinstance(r, weakref.ref))
        print(weakref.getweakrefcount(target), [type(x).__name__ for x in weakref.getweakrefs(target)], r in weakref.getweakrefs(target))
        if type(target) is not set: print(hash(r) == hash(target), {r: 3}[plain])
        del target; print(r(), s(), len(ends), ends[-1][:2]); print(r == s, r == r)
o = C(); r, check, target = node.valued(o, ended, 7); print(r(), check, target is o, r.value) if r() is not o else print("same", check, target is o, r.value)
kept = weakref.WeakKeyDictionary(); kept[o] = r; gc.collect(); print(len(kept), kept[o] is r); del o, target; print(len(kept), ends[-1])
r.value = r; r = s = None; gc.collect(); ends.clear(); plain = None; gc.collect(); print(node.count() - start)
# a type of C with a `tp_vectorcall`: Python's calls use it too, not those of a subclass, nor an explicit `type.__call__`
import os, subprocess, sys
class Slow(node.Fast): pass
sys.stdout.flush()
for f in node.Fast, Slow, lambda *a, **k: type.__call__(node.Fast, *a, **k), node.Fast.__new__:
    for a, k in ((), {}), ((1, 2), {}), ((), {"x": 1}):
        try: r = type(f(*((node.Fast,) if f == node.Fast.__new__ else ()), *a, **k)).__name__
        except TypeError as e: r = e
        print(r, flush=True)
# finalizers of what an iterator gives to C code run when it releases it
for base in object, list, tuple, str, dict, int, set, bytes:
    class L(base):
        def __del__(self): print(" del", self.name, end="", flush=True)
        def __len__(self): return 0
    def new(n): o = L(); o.name = n; return o
    def g(): yield new("a"); print("next", flush=True); yield new("b")
    print(base.__name__, flush=True); node.consume(g()); node.consume(map(new, "cd")); node.consume(iter([new("e")]))
# an iterator on a list that C code holds sees what changes in it meanwhile
class Grow:
    name = "grow"
    def __len__(self):
        if len(items) < 6: items.append(Grow()); items.append(Grow())
        elif len(items) == 6: del items[4:]
        return len(items)
items = [Grow()]; node.consume(items); print(len(items), flush=True)
items = [Grow() for _ in range(5)]; i = iter(items); next(i); node.consume(i); print(len(items), list(i), flush=True)
# a tuple that C fills again: its items keep no reference (each kept one, and then never ended)
print(node.refill(lambda t: t[0] is None, [C(), C(), "text é", [], 7.5, 1 << 70]), flush=True)
# a long list, item by item through its iterator: a step must not look at the whole list (it took 45 µs each here, 3 s for this one)
import time
items = [(i,) for i in range(80000)]; t = time.process_time(); print(node.walk(items), time.process_time() - t < 1.5, flush=True)
# the collector knows the objects of a type of C if the type says so
one, other = node.Fast(), node.Node(); found = gc.get_objects()
print([gc.is_tracked(x) for x in (one, other)], [any(x is y for y in found) for x in (one, other)], flush=True); del one, other, found
# the fields of a new object are empty, whatever gives the memory
for how in "malloc", "debug", "malloc_debug":
    print(how, subprocess.run([sys.executable, "-c", "import node; print(node.empty())"], env={**os.environ, "PYTHONMALLOC": how}, capture_output=True, text=True).stdout)
