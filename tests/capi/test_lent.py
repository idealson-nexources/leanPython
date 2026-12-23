import collections
import gc
import heapq
import random
import weakref
from lent import *


class L(list): pass
class D(dict): pass
class Z(set): pass
class A: pass


def lists(l):
    n = keep(l)
    def both(what):
        print(what, l, see(n) == tuple(l), all(a is b for a, b in zip(see(n), l)), len(l))
    both("kept")
    l.append("x"); both("append"); l += [7, 8]; both("+="); l[0] = "first"; both("[0]"); l[1:3] = "abc"; both("slice"); del l[2]; both("del"); l.insert(1, None); both("insert")
    l.reverse(); both("reverse"); l.sort(key=str); both("sort"); l.extend(i for i in range(3)); both("extend"); l.pop(); l.pop(0); both("pop"); l.remove("a"); both("remove"); l *= 2; both("*=")
    put(n, 1, "by C"); print(l[1], l.index("by C"), "by C" in l, l.count("by C")); both("put")
    put(n, 0, "again"); l.append("after"); both("put, append")
    put(n, 0, "lost?"); l[2] = "py"; both("put, [2]")
    put(n, 2, 5); a, *b = l; print(b); put(n, 2, 6); print([*l], (*l,), l == list(l), l[::2], l + [1], str(l)); put(n, 2, 7); print(l.copy()); put(n, 2, 8); print(sum(x for x in l if type(x) is int))
    for i, x in enumerate(l):
        if i == 0: put(n, 1, "seen in the loop")
        if i == 1: print(x)
    print(putcall(n, 0, "in", lambda: l[0])); print(putcall(n, 0, "in", lambda: l.append("more"))[1] == tuple(l), l[0])
    print(putcall(n, 1, "in", lambda: l.__setitem__(0, "both"))[1][:2], l[:2])
    append(n, "one"); append(n, "two"); both("append of C"); l.append("three"); both("append"); append(n, "four"); print(l[-1], len(l)); both("append of C")
    l.clear(); both("clear"); append(n, 1); both("append of C"); l.pop(); both("pop")
lists([1, 2, 3])
lists(L("abc"))

l = [5, 3, 8, 1]; n = keep(l); put(n, 0, 0); heapq.heapify(l); print(l, see(n)); put(n, 3, 9); print(heapq.heappop(l), l, see(n)); heapq.heappush(l, 2); print(see(n))

for d in {}, D(), collections.OrderedDict(), collections.defaultdict(int), collections.Counter():
    n = keep(d); r = [see(n)]
    d["a"] = 1; r.append(see(n)); d["a"] = 2; r.append(see(n)); d.update(b=1, c=2); r.append(see(n)); d.setdefault("e", 1); r.append(see(n)); del d["a"]; r.append(see(n)); d.pop("b"); r.append(see(n))
    d |= {"z": 1}; r.append(see(n)); d.popitem(); r.append(see(n)); d.clear(); r.append(see(n)); print(type(d).__name__, r)
for s in set(), Z():
    n = keep(s); r = [see(n)]
    s.add(1); r.append(see(n)); s.add(1); r.append(see(n)); s |= {2, 3}; r.append(see(n)); s.discard(1); r.append(see(n)); s -= {2}; r.append(see(n)); s.update("abc"); r.append(see(n)); s.pop(); r.append(see(n)); s.clear(); r.append(see(n)); print(r)
o = A(); n = keep(o.__dict__); r = [see(n)]; o.x = 1; r.append(see(n)); o.y = 2; r.append(see(n)); del o.x; r.append(see(n)); setattr(o, "z", 1); r.append(see(n)); print(r)
n = keep(globals()); k = see(n); new_name = 1; print(see(n) - k); del new_name; print(see(n) - k)
b = bytearray(b"ab"); n = keep(b); b += b"cd"; c = bytes(b); b[0] = 65; b.append(1); print(see(n), c); del b[1:3]; print(see(n))
drop()

print(fill(5, str), fill(3, lambda i: gc.collect() and None or [i]), fill(0, str))
try: fill(4, lambda i: 1 // (2 - i))
except ZeroDivisionError as e: print(e)

print(grow(5, lambda l: print(l, len(l))))
seen = []
def look(l): seen.append((l, len(l))); l and l.append(l.pop())
print(grow(7, look))
print([(l is seen[0][0], n) for l, n in seen])
# items live as long as the list, and no longer
def count(f):
    o = A(); w = weakref.ref(o); f(o); del o; gc.collect(); return w()
def made(o): return fill(2, lambda i: (o,))[1][0] is o
def added(o): l = []; n = keep(l); append(n, [o]); len(l); append(n, o); drop()
def both(o): l = [o]; n = keep(l); l.append(o); see(n); put(n, 0, None); drop()
print([count(f) for f in (made, added, both)])
o = A(); w = weakref.ref(o); l = [o]; n = keep(l); del o; print(w() is not None); put(n, 0, None); print(l, w()); drop()
o = A(); w = weakref.ref(o); l = [0]; n = keep(l); put(n, 0, o); del o; gc.collect(); print(w() is l[0]); del l; gc.collect(); print(w() is not None); drop(); print(w())
o = A(); w = weakref.ref(o); o.l = [o]; keep(o.l); drop(); del o; gc.collect(); print(w())

# any order of changes on both sides
rnd = random.Random(5)
for _ in range(60):
    l = list(range(rnd.randrange(6))); ns = [keep(l)]; m = list(l); d = {}; nd = keep(d)
    for step in range(60):
        k = rnd.randrange(9); x = rnd.randrange(1000); i = rnd.randrange(len(m)) if m else 0
        if k == 0: l.append(x); m.append(x)
        elif k == 1: append(ns[0], x); m.append(x)
        elif k == 2 and m: put(ns[0], i, x); m[i] = x
        elif k == 3 and m: l[i] = x; m[i] = x
        elif k == 4 and m: del l[i]; del m[i]
        elif k == 5: assert see(ns[0]) == tuple(m), step
        elif k == 6: assert l == m, step
        elif k == 7 and m: assert putcall(ns[0], i, x, lambda: l.append(x))[1][-1] == x; m[i] = x; m.append(x)
        elif k == 8: d[x % 9] = x; assert see(nd) == len(d)
    assert l == m and see(ns[0]) == tuple(m)
    drop()
many = [[i] for i in range(3000)]
for i, l in enumerate(many[:60]): keep(l)
for i, l in enumerate(many[:60]): put(i, 0, -i); l.append(i)
print(sum(sum(l) for l in many), all(see(i) == (-i, i) for i in range(60))); drop()
