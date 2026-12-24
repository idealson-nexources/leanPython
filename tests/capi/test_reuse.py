import reuse, sys
print(list(reuse.pairs()))
for k, v in reuse.pairs(): print(k, v)
a, b, *c = reuse.pairs(); print(a, b, c)
for s in "abc", "", "é", "日本", "x" * 100:
    t = reuse.text(s); print(type(t).__name__, t == s, len(t), t + "!", {t: 1}[s]); del t
class C(metaclass=reuse.Meta): x = 1
class D(C, metaclass=reuse.Meta): __slots__ = ("a",)
print(reuse.name(C), reuse.name(D), D.x, C().x, D.__basicsize__ > 16)
for i in range(9): print(reuse.again(i), end=" ")
print(reuse.digits() == 1 + (5 << 60), reuse.digits())
print(reuse.named(option=3), reuse.named(1, other=2, option=4), reuse.named(**{"option": 5}))
p = reuse.pairs(); print(getattr(p, "nothing", 7), hasattr(p, "nothing"))
try: p.nothing
except SystemError: print("SystemError")
class D:
    def __del__(self): seen.append(1)
seen = []; reuse.keep(D()); print(reuse.drop(seen), seen)
d = {1: 2, 3: 4}; v = reuse.views(d); print(v, len(v[2]), 3 in v[0], sorted(v[2]), v[0] & {1}); d[5] = 6; print(v[1])
del v; print(sys.getrefcount(d)); print(reuse.lasting(), reuse.lasting(), (), "a", reuse.one("ab"))
E = reuse.early([1]); print(E.__name__, E.early, "early" in E.__dict__, E.__mro__)
# the value that iterators end with
import asyncio
def g(x): yield 1; return x
loop = asyncio.new_event_loop(); f = loop.create_future(); f.set_result([7])
class I:
    def __next__(self): raise StopIteration(8)
print(reuse.end(g(5)), reuse.end(g(None)), reuse.end(iter([1])), reuse.end(iter(f)), reuse.end(g((1, 2))), reuse.end(I()))
print([reuse.end2(x) for _ in range(3) for x in (g(5), g(None), iter(f), g("a" + str(_)), I())]); loop.close()
# machine code goes before the source, for a package too
import os, shutil, subprocess, tempfile
with tempfile.TemporaryDirectory() as d:
    p = os.path.join(d, "reuse"); os.mkdir(p); shutil.copy(reuse.__file__, os.path.join(p, "__init__" + os.path.basename(reuse.__file__).removeprefix("reuse")))
    with open(os.path.join(p, "__init__.py"), "w") as f: f.write("wrong = 1")
    print(subprocess.run([sys.executable, "-c", "import os, reuse; print(os.path.basename(reuse.__file__), hasattr(reuse, 'wrong'), len(reuse.__path__))"], env={**os.environ, "PYTHONPATH": d}, capture_output=True, text=True).stdout)
# a NaN that goes through C is still the same one
x = float("nan"); t = reuse.named(option=(x, [x])); print(x in t, t == (x, [x]), reuse.same(x, t[0]), reuse.same(x, float("nan")))
# frames whose blocks stand where that of another one was: in functions, generators and threads, with and without a reference that outlives the call
import threading
places, wrong, kept = [], [], []
def look(name, hold):
    place, *seen, f = reuse.frame(hold)
    places.append(place)
    if seen != ["look", look.__code__.co_firstlineno + 1] or f and f.f_locals["name"] != name: wrong.append((name, seen))
    return f
def walk(name):
    for i in range(3): yield reuse.frame(i == 1)
for i in range(400):
    f = look(i, i % 3 == 0)
    if f and i % 6 == 0: kept.append(f)
    if i % 40 == 0: kept.clear()
    for place, name, line, g in walk(i):
        places.append(place)
        if name != "walk" or g and g.f_locals["name"] != i: wrong.append((i, name))
    if i % 50 == 0:
        t = threading.Thread(target=lambda: [look(k, k % 2) for k in range(9)]); t.start(); t.join()
print(len(places), len(set(places)) < len(places), wrong, sorted(f.f_locals["name"] for f in kept))
