import codecs
import weakref
from live import *

def show(f, *a):
    try: r = f(*a)
    except Exception as e: r = f"{type(e).__name__}: {e}"
    return r

# a key whose comparison changes the dict where it is looked for
class Key:
    def __init__(self, n, do=None, same=True): self.n, self.do, self.same, self.asked = n, do, same, 0
    def __hash__(self): return 7
    def __eq__(self, other):
        self.asked += 1
        do, self.do = self.do, None
        if do: do()
        return self.same
    def __repr__(self): return f"Key({self.n})"

def changes(d, first):
    def again(): d.pop(first); d[first] = "again"
    def many():
        for i in range(100, 150): d[i] = i
    def more():
        for i in range(100, 150): d[i] = i
        d[first] = "more"
    return {"nothing": lambda: None, "value": lambda: d.__setitem__(first, "new"), "clear": d.clear, "again": again, "many": many, "more": more}

for same in (True, False):
    for name in changes({}, None):
        for f in (get, has, setdefault, set, del_, pop):
            first = Key(1, None, same); d = {first: "old", "x": 0}
            k = Key(2, None, same); first.do = changes(d, first)[name]
            r = show(f, d, k, "default") if f in (setdefault, set, pop) else show(f, d, k)
            print(same, name, f.__name__, repr(r), first.asked, k.asked, len(d), [d[x] for x in d if x is first or x is k])

d = {"x": 1}; k = Key(1)
print(show(pop, {}, []), show(pop, {}, [], 5), show(pop, d, []), show(pop, d, "y"), show(pop, d, "y", 6), show(pop, d, "x"), d)
for over in (0, 1, 2):
    a, b = Key(1), Key(2); d = {a: 1, "z": 0}; e = {b: 2, "w": 3}
    print(over, show(merge, d, e, over), a.asked, b.asked, d)

# pairs that come one after the other, while the dict changes
d = {}
def pair_by_pair():
    for i in range(3):
        yield i, list(d)
    yield from [(0, "again"), (1, "again")]
pairs(d, pair_by_pair(), 1); print(d)
pairs(d, pair_by_pair(), 0); print(d)
def cut_short():
    yield "a", 1
    yield "b"
print(show(pairs, d, cut_short(), 1), "a" in d)
d = {}; first = Key(1, d.clear); d[first] = 1; k = Key(2)
pairs(d, [(k, 2)], 0); print(d, first.asked, k.asked)

# items that are counted while the list changes
class Item:
    def __init__(self, l): self.l, self.asked = l, 0
    def __eq__(self, other):
        self.asked += 1
        if len(self.l) > 3: self.l.pop()
        return True
l = list(range(10)); x = Item(l); print(count(l, x), x.asked, l)
def numbers():
    for i in range(5):
        print("number", i)
        yield i
class Loud:
    def __eq__(self, other): print("asked", other); return other > 2
print(count(numbers(), Loud()))

# what a list loses to C ends then
told = []
l = [End(told, i) for i in range(6)]
cut(l, 1, 3); print(told); told.clear()
cut(l, 2, 100); print(told, len(l)); told.clear()
o = l[0]; cut(l, 0, 1); print(told, len(l)); del o; print(told)
class Py: pass
l = [Py() for i in range(4)]; refs = [weakref.ref(x) for x in l]
cut(l, 1, 3); print([r() is None for r in refs], len(l))

# the bytes are in use while they are decoded
b = bytearray(b"a\xffb")
def handler(e):
    print(show(b.append, 1), show(b.clear))
    b[2] = 99
    return "?", e.end
codecs.register_error("live", handler)
print(ascii(decode(b, "ascii", "live")), b); b.append(1)
print([show(decode, x, "nope", None) for x in (b"", bytearray(), memoryview(b""), b"a", "", "a", 1)])
print(show(decode, memoryview(b"abcd")[::2], None, None), show(decode, memoryview(b"abcd"), None, None), show(decode, b"\xe9", "latin-1", None))
