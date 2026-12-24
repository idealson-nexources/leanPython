# The tuple that an iterator gave last is used again when nothing else holds it, and only then.
import itertools as it
import sys
from itertools import combinations, combinations_with_replacement, permutations, product, zip_longest

makers = {
    "zip": lambda: zip("abcd", range(4)),
    "zip strict": lambda: zip("abcd", range(4), strict=True),
    "enumerate": lambda: enumerate("abcd"),
    "enumerate from": lambda: enumerate("abcd", 10 ** 30),
    "combinations": lambda: combinations("abcd", 2),
    "with replacement": lambda: combinations_with_replacement("abc", 2),
    "permutations": lambda: permutations("abc", 2),
    "product": lambda: product("ab", "cd"),
    "zip_longest": lambda: zip_longest("abcd", "xy", fillvalue="-"),
    "zip of zips": lambda: zip(zip("abc", "def"), enumerate("ghi")),
}
for name, make in makers.items():
    kept = list(make())
    ids = len(set(map(id, make())))
    # one round in two is kept: it must stay as it was
    some = []
    for i, t in enumerate(make()):
        if i % 2:
            some.append(t)
    print(name, ids, len(set(map(id, kept))) == len(kept), some == kept[1::2], kept)

# every form of keeping
z = zip("abcdef", "uvwxyz")
a = next(z)
b = [next(z)]
c = {next(z): 1}
d = {"k": next(z)}
def g(t):
    yield
    yield t
e = g(next(z))
next(e)
f = next(z)
print(a, b, c, d, next(e), f, next(z, "end"))

# a tuple of a tuple
z = enumerate(zip("abc", "xyz"))
inner = next(z)[1]
print(inner, next(z), inner, list(z), inner)

# iterators that fail, or that use the iterator they are in
class Fails:
    def __init__(self): self.n = 0
    def __iter__(self): return self
    def __next__(self):
        self.n += 1
        if self.n == 2: raise ValueError("second")
        if self.n == 5: raise StopIteration
        return self.n
z = zip("abcdef", Fails())
out = []
while True:
    try: out.append(next(z))
    except ValueError as err: out.append(str(err))
    except StopIteration: break
print(out)

class Inside:
    def __iter__(self): return self
    n = 0
    def __next__(self):
        self.n += 1
        if self.n == 2: seen.append(next(whole))
        if self.n > 4: raise StopIteration
        return self.n
seen = []
whole = zip(it.count(), Inside())
print([t for t in whole], seen)

# the last tuple stays, with what it holds, until the next one
class O:
    def __init__(self, n): self.n = n
    def __del__(self): print("del", self.n)
z = enumerate(O(n) for n in range(2))
next(z); print("after 0")
next(z); print("after 1")
print(next(z, None))
del z
objects = [object() for i in range(3)]
before = [sys.getrefcount(o) for o in objects]
print(before, [sys.getrefcount(o) for o, n in zip(objects, before)])

# cycles through the last tuple are collected
import gc, weakref
class Node: pass
n = Node()
n.z = zip([n])
next(n.z)
w = weakref.ref(n)
del n
gc.collect()
print(w())

# `zip`, `enumerate` and `zip_longest` hold the tuple they gave first: once the program lets it go, it is used again
for name, make in makers.items():
    if "zip" in name or "enum" in name:
        z = make()
        a = next(z)
        first = id(a)
        b = next(z)
        second = id(b)
        del a
        c = next(z)
        print(name, first == second, first == id(c), b, c)
