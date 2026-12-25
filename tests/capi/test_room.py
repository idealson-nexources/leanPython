# What the objects that C makes take, that their memory comes back, and dicts and sets whose size is written into their block when Lean changed them.
import collections, gc, weakref
import room

# many dicts at once, given to Python and dropped: first of all, before anything left free memory. CPython keeps 14 bytes for each; 486 stayed here once
room.make(0, 100); x = room.give(); del x; gc.collect(); a = room.memory()
room.make(0, 200000); x = room.give(); del x; gc.collect()
left = (room.memory() - a) / 200000; print("left by 200,000 dicts:", "little" if left < 200 else left)

N = 100000
names = ["dict", "dict, presized", "dict, one key", "list", "list, one item", "tuple", "text", "bytes", "int", "float"]
# bytes for each: CPython takes 40 to 201, we take 86 to 134, 391 for a dict with a key
most = [200, 200, 450, 200, 200, 200, 200, 200, 200, 200]
for k, name in enumerate(names):
    room.make(k, 100); room.drop(); gc.collect(); a = room.memory()
    room.make(k, N); each = (room.memory() - a) / N
    print(name, "held:", "little" if each <= most[k] else each)
    room.drop()

# made, given to Python and dropped, many at once: what the first rounds took is enough for the others
def rounds(kind, n, count):
    for _ in range(count):
        room.make(kind, n); x = room.give(); assert len(x) == n; del x
    gc.collect(); return room.memory()
for k in 0, 2, 4, 6:
    # free pages go back to the system or not yet: 50 to 100 MB from one round to the next, so the most at first against the least at the end
    a = max(rounds(k, N, 2) for _ in range(3)); rounds(k, N, 4); b = min(rounds(k, N, 2) for _ in range(3))
    print(names[k], "in rounds:", "no more" if b - a < 6 << 20 else (a, b))
# with a collection after each round: 10 to 17 MB stayed each time once, free but in pieces, since blocks of dicts that were gone lay among the arrays
# of the collector
m = []
for i in range(16):
    room.make(0, 300000); x = room.give(); del x; gc.collect(); m.append(room.memory() >> 20)
print("a collection each round:", "no more" if m[-1] - m[3] < 40 else m)

# the sizes in the blocks, and the numbers of dicts, after code of Python changed them
def change(f, *a): print(f.__name__, *room.sizes(f, a))
def one(d): d["a"] = 1; d["b"] = 2
def none(d): d.get("a")
def same(d): d["a"] = 3
def gone(d): del d["a"]
def back(d): d.pop("b"); d.setdefault("c", 1); d.update(e=1, f=2); d |= {"g": 1}
def last(d): d.popitem()
def empty(d): d.clear()
def add(s): s.add(1); s |= {2, 3}
def less(s): s.discard(1); s.pop()
def both(d, s, e): v = [0]; d["x"] = v; s.add("x"); e["x"] = v; e["y"] = v; d["y"] = v; d["z"] = v
d, s = {}, set()
for g in one, none, same, gone, back, last, empty, none: change(g, d)
for g in add, less, empty: change(g, s)
change(both, d, s, {})
class D(dict): pass
class S(set): pass
o = collections.OrderedDict(z=1)
change(both, D(d), S(s), o); change(both, o, S(), D())
def twice(d, e): d[len(d)] = 1; e[len(e)] = 1
change(twice, d, d); change(twice, d, D(d))
def many(*ds):
    for i, x in enumerate(ds): x[i] = i
r = room.sizes(many, tuple({} for _ in range(200))); print(len(r), set(r))
def nested(d): d[1] = 1; print("inside", *room.sizes(one, (d,))); d[2] = 2
change(nested, d)

# a dict that nobody has looked at
for w in range(24):
    for x in "k", [], {"q": 1}, dict, lambda *a, **k: (a, k):
        if w == 9 and type(x) is not dict or w == 18 and type(x) is not list: continue
        try: print(w, type(x).__name__, room.fresh(w, x) if type(x) is not type(lambda: 0) or w in (10, 14) else "")
        except Exception as e: print(w, type(x).__name__, type(e).__name__, e)
        if w == 18: print(x)
l = []; room.fresh(18, l); room.fresh(18, l); print(l, l[0] is l[1])
class T: pass
t = T(); w = weakref.ref(t); room.loop(t); del t; print("still there:", w() is not None); gc.collect(); print("collected:", w() is None)
def f(d): d["a"] = 1; d["b"] = 1; n = room.let_go(); d["c"] = 1; return n, room.let_go(), d
print(room.apart(f))
def f(d): kept.append(d); d["a"] = 1; return room.let_go()
kept = []; print(room.apart(f), kept); kept[0]["b"] = 2; change(same, kept[0]); change(gone, kept[0])
