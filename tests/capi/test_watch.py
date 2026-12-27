import collections, gc, io, sys, types, weakref
import watch

DICT, FUNC, CODE = range(3)
events = []


def shown():
    print("  ", " ".join(events) or "-")
    events.clear()


def step(what):
    print(what)
    shown()


sys.unraisablehook = lambda u: print("  unraisable:", type(u.exc_value).__name__, u.exc_value, "|", str(u.err_msg), "|", cut(u.object))


def cut(s):
    "The text without the address in it."
    a, _, b = str(s).partition(" at 0x")
    return a + " at" + b.lstrip("0123456789abcdef") if b else a


# --- dicts ---

names = ["new", "mod", "del", "clone", "clear", "dealloc"]


def on_dict(event, d, key, value):
    if event == 5:
        return events.append(f"dealloc({d})")
    # the dict still has what it had
    old = d.get(key, "none") if event < 3 else len(d)
    if event == 3:
        key = dict(key)
    events.append(f"{names[event]}({key!r}, {value!r}; {old!r})")


w = watch.add(DICT, 0, on_dict)


def new(*a, **k):
    d = dict(*a, **k)
    watch.watch(w, d)
    return d


d = new()
d["a"] = 1; step("new key")
d["a"] = 2; step("other value")
d["a"] = 2; step("same value")
d["b"] = v = [1]; d["b"] = v; d["b"] = [1]; step("same object, then an equal one")
del d["a"]; step("del")
try:
    del d["zz"]
except KeyError:
    step("del of a key that is not there")
d.pop("b"); step("pop")
d.pop("b", None); step("pop of a key that is not there")
d.setdefault("s", 5); d.setdefault("s", 6); step("setdefault, twice")
d["t"] = 1; events.clear(); d.popitem(); step("popitem")
d.update({"s": 5, "u": 1}); step("update")
d.update(s=7, x=8); step("update with keywords")
d.update([("s", 9), ("y", 10)]); step("update from pairs")
d |= {"z": 1, "s": 9}; step("|=")
d |= [("z", 2)]; step("|= from pairs")
d | {"q": 1}; {"q": 1} | d; dict(d); d.copy(); {**d}; dict(d.items()); step("| dict() copy {**d}: nothing")
d.clear(); step("clear")
d.clear(); step("clear, empty")
d.update({}); step("update from nothing")
d.update({"a": 1, "b": 2}); step("update of an empty one")
d.clear(); d.update({"a": 1}); step("clear, update with one key")
d.clear(); d.update(a=1); step("clear, update with one keyword")
d.clear(); d.update([("a", 1), ("b", 2)]); step("clear, update from pairs")
del d["a"], d["b"]; events.clear(); d.clear(); step("clear once all keys were deleted")
d["a"] = 1; del d["a"]; events.clear(); d.update({"b": 1}); step("update once all keys were deleted")
d.clear(); d |= {"a": 1, "b": 2}; step("clear, |=")
s = {i: i for i in range(12)}; del s[3]; d.clear(); events.clear(); d.update(s); step("update from a dict with a hole")
s = {i: i for i in range(12)}; d.clear(); events.clear(); d.update(s); step("update from one without")
for i in range(12):
    del d[i]
step("del of all")
d.clear(); step("clear")
d.__init__({"a": 1}); d.__init__(b=2); step("__init__")
d.__setitem__("c", 3); d.__delitem__("c"); d.__ior__({"d": 4}); step("methods")
watch.writes(d, {"a": 0, "m": 1}); step("from C")
for i in range(5):
    d[i] = i
step("in a loop")
while d:
    d.popitem()
step("popitem until it is empty")
# the key that is told may be the one that the dict has
d[1] = 1; events.clear(); d[1.0] = 2; d[True] = 3; events[:] = [e.partition("(")[0] + e.partition(", ")[2] for e in events]; step("equal keys of several types")

watched = new()


class D(dict):
    def __new__(cls):
        return watched


print("fromkeys"); D.fromkeys("ab", 1); shown()
D.fromkeys({"a": 0, "c": 0}, 2); shown()


class S(dict):
    pass


d = S(a=1)
watch.watch(w, d)
d["b"] = 1; d["b"] = 1; del d["a"]; d.update(q=2); d.x = 1; step("a class derived from dict")


class C:
    k = 0


o = C()
o.a = 1
watch.watch(w, o.__dict__)
o.b = 2; step("attribute")
o.b = 3; step("attribute, other value")
o.b = 3; step("attribute, same value")
del o.b; step("del of an attribute")
setattr(o, "k", 5); o.k += 1; step("setattr, +=")
object.__setattr__(o, "c", 1); object.__delattr__(o, "c"); step("object.__setattr__")
o.__dict__.update(a=5); o.__dict__["n"] = 1; step("through __dict__")
o.__dict__ = {"new": 1}; o.b = 1; step("another __dict__")

g = {"__builtins__": __builtins__}
watch.watch(w, g)
exec("x = 1\nx = 1\nx = 2\ndef f():\n    global y\n    y = 1\n    y = 1\n    y = 3\n    del y\n", g)
events[:] = [e if "function" not in e else "new('f', function)" for e in events]
step("names of a module")
g["f"](); step("global names of a function")
exec("del x\nfor i in range(3): pass\nimport sys as s", g); events[-1] = "s"; step("del, for, import")
m = types.ModuleType("m")
watch.watch(w, m.__dict__)
m.a = 1; m.a = 1; m.a = 2; del m.a; step("attributes of a module")

# two watchers, one that raises, one that takes itself away


def bad(*a):
    raise RuntimeError("boom!")


w1 = watch.add(DICT, 1, bad)
w2 = watch.add(DICT, 2, lambda e, d, k, v: events.append("third"))
print("ids", w, w1, w2)
d = new()
watch.watch(w1, d); watch.watch(w2, d)
d["a"] = 1; step("an error does not stop the others")
print(d)
d.update({"a": 2}); d.clear(); d.update({"b": 2}); step("the other events")
try:
    d[[]] = 1
except TypeError as e:
    step("an error of the write itself")
watch.unwatch(w1, d)
d["a"] = 3; step("without the one that raises")
watch.unwatch(w, d); watch.unwatch(w2, d)
d["a"] = 4; step("without any")
watch.watch(w, d); watch.watch(w, d)
d["a"] = 5; step("watched twice")
watch.clear(DICT, 1)
print("free id", watch.add(DICT, 1, lambda *a: events.append("second")))
watch.watch(w1, d)
d["a"] = 6; watch.clear(DICT, 1); d["a"] = 7; step("before and after the end of a watcher")
watch.add(DICT, 1, lambda *a: events.append("again"))
d["a"] = 8; step("a new watcher with the id of one that this dict had")
watch.clear(DICT, 1)
for f, i, x in [(watch.watch, w, 1), (watch.watch, -1, {}), (watch.watch, 8, {}), (watch.watch, 5, {}), (watch.unwatch, w, []), (watch.unwatch, 9, {}),
                (watch.clear_id, 0, -1), (watch.clear_id, 0, 8), (watch.clear_id, 0, 6), (watch.clear_id, 1, -1), (watch.clear_id, 1, 8), (watch.clear_id, 1, 6),
                (watch.clear_id, 2, -1), (watch.clear_id, 2, 8), (watch.clear_id, 2, 6)]:
    try:
        f(i, x)
    except (ValueError, TypeError) as e:
        print(type(e).__name__, e)
more = []
try:
    while True:
        more.append(watch.add(DICT, 3, on_dict))
except RuntimeError as e:
    print(e, more)
for i in more:
    watch.clear_id(DICT, i)
watch.clear(DICT, 2)

# a watcher that writes into the dict: what it wrote stays, and it is told of it
depth = 0


def writer(event, d, key, value):
    global depth
    events.append(f"{names[event]}({key!r}, {value!r})")
    if event < 3 and depth == 0:
        depth = 1
        d["w"] = key
        depth = 0


watch.clear(DICT, 0)
print("id", watch.add(DICT, 0, writer))
d = new({"a": 1, "w": 0})
d["b"] = 1; step("writes while a key is added"); print(d)
d["b"] = 2; step("while a value changes"); print(d)
del d["b"]; step("while a key goes"); print(d)

# classes derived from `dict`: the watcher gets the object itself
class D(dict): pass
class Slots(dict): __slots__ = ("x",)


def on_own(event, d, key, value):
    events.append(f"{names[event]}({'' if event == 5 else type(d).__name__ if d is own else d!r}, {key!r}, {value!r})")


watch.clear(DICT, 0); watch.add(DICT, 0, on_own)
for own in D(), Slots(), collections.OrderedDict(), collections.defaultdict(list), collections.Counter():
    watch.watch(0, own); own["a"] = 1; own["a"] = 2; own.update(b=3); own |= {"c": 4}; del own["a"]; step("a class of its own")
    own.clear(); own |= {"a": 1, "b": 2}; own.clear(); own.update(collections.OrderedDict(a=1, b=2)); step("a copy")
events.clear(); own = None; step("its end")

# CPython breaks its dict here: only what it should give is compared
ours = "LeanPython" in sys.version


def emptier(event, d, key, value):
    if event < 3:
        d.clear()


def deleter(event, d, key, value):
    if event == 1:
        del d[key]


def grower(event, d, key, value):
    n = 50 if key == "b" else key - 1 if type(key) is int else 0
    if event == 0 and n:
        d[n] = 0
    if key == "b":
        d["c"] = d["d"] = d["e"] = 0


if ours:
    watch.clear(DICT, 0); watch.add(DICT, 0, emptier)
    d = new({"a": 1, "b": 2}); d["c"] = 3; print(d)
    d = new({"a": 1, "b": 2}); d["a"] = 3; print(d)
    d = new({"a": 1, "b": 2}); del d["a"]; print(d)
    d = new({"a": 1, "b": 2}); d.update(q=1, r=2); print(d)
    watch.clear(DICT, 0); watch.add(DICT, 0, deleter)
    d = new({"a": 1, "b": 2}); d["a"] = 3; print(d)
    watch.clear(DICT, 0); watch.add(DICT, 0, grower)
    d = new({"a": 1}); d["b"] = 2; print(len(d), d["b"], d["a"], list(d)[-5:])
else:
    print({"c": 3}); print({"a": 3}); print({}); print({"r": 2})
    print({"b": 2, "a": 3})
    print(55, 2, 1, [50, "c", "d", "e", "b"])
watch.clear(DICT, 0)

# reads of the dict by the watcher, and the ends
watch.add(DICT, 0, on_dict)
d = new(a=1); watch.note(d, "first"); del d; step("end of a dict")
d = new(a=1); watch.note(d, "second"); d["d"] = 1; d = None; step("written, then ended")
# the collector of CPython clears some of the dicts of a cycle before they end
d = new(); watch.note(d, "cycle"); d["d"] = d; events.clear(); del d; shown(); gc.collect()
events[:] = [e for e in events if e.startswith("dealloc")]; events[:] = [e.partition("(")[0] for e in events]; step("a cycle")
o = C(); o.x = 1; watch.watch(w, o.__dict__); watch.note(o.__dict__, "of an instance"); r = weakref.ref(o); del o; step("an instance"); print(r())


# what they held is finalized in its order, and they are gone then
class Z:
    def __init__(self, n):
        self.n = n

    def __del__(self):
        print("end of", self.n)


o = C(); o.x = Z(1); o.y = Z(2); watch.watch(w, o.__dict__); watch.note(o.__dict__, "of another"); r = weakref.ref(o); del o; print(r())
events[:] = [e.partition("(")[0] for e in events]; step("an instance and what it held")
d = new(a=Z(3)); watch.note(d, "third"); d["d"] = Z(4); events.clear(); del d; events[:] = [e.partition("(")[0] for e in events]; step("a dict and what it held")


class E:
    def __del__(self):
        events.append("__del__")


d = new(); d["e"] = E(); events.clear(); d["e"] = 1; events[:] = [e.partition("(")[0] for e in events]; step("a value that has a finalizer")
d["e"] = E(); events.clear(); del d["e"]; events[:] = [e.partition("(")[0] for e in events]; step("the same, deleted")
big = new(); n = 0
watch.clear(DICT, 0)
watch.add(DICT, 0, lambda *a: globals().__setitem__("n", n + 1))
for i in range(2000):
    big[i] = i
for i in range(0, 2000, 2):
    del big[i]
print(n, len(big), sum(big.values()))
watch.clear(DICT, 0)
big[0] = 0; print(n)

# --- functions ---

fnames = ["create", "destroy", "code", "defaults", "kwdefaults"]


def text(x):
    return cut(x) if isinstance(x, types.CodeType) else repr(x)


def on_func(event, f, value, id_):
    if event == 1:
        # CPython's collector has taken the name from a function that was in a cycle
        return events.append(f"destroy({f}, {value if f != 'i' else '-'}, {id_ == known.get(f)})")
    # what it has before the change
    events.append(f"{fnames[event]}({f.__qualname__}, {text(value)}; {f.__defaults__}, {f.__kwdefaults__}, {f.__code__.co_name})")


known = {}
print("id", watch.add(FUNC, 0, on_func))


def f(a, b=1, *, c=2):
    pass


step("def")
known["f"] = id(f); watch.note(f, "f")
f.__defaults__ = (5,); step("__defaults__")
f.__defaults__ = (5,); f.__defaults__ = None; del f.__defaults__; step("__defaults__ again")
f.__kwdefaults__ = {"c": 3}; f.__kwdefaults__ = None; del f.__kwdefaults__; step("__kwdefaults__")
f.__code__ = (lambda a, b: 0).__code__; events.sort(); step("__code__")
watch.defaults(f, (7,), {"c": 8}); step("from C")
f.__name__ = "g"; f.x = 1; f.__doc__ = "d"; step("others: nothing")
del f; step("end")
g = lambda x=3: x; step("lambda")
known["g"] = id(g); watch.note(g, "g"); g = None; step("end")
fs = [(lambda: i) for i in range(3)]; step("in a comprehension"); del fs; events.clear()


class K:
    def m(self): pass
    @staticmethod
    def s(): pass


step("in a class")
del K; gc.collect(); print(len(events)); events.clear()
h = types.FunctionType((lambda q: 0).__code__, {}, "h", (1,)); events[:] = events[-1:]; step("FunctionType")
h = watch.newfunc(h.__code__, {}); print(events[0]); events.clear()


def outer():
    def inner(): pass
    inner.me = inner
    return inner


class Ends:
    def __init__(self, n): self.n = n
    def __del__(self): events.append(f"end of {self.n}")


def holder():
    x = Ends(1)
    def has(*a): return x
    w = watch.add(DICT, 0, has)
    x = Ends(2); step("another value in a closure that C has")
    x = None; step("and None")
    watch.clear(DICT, w)


events.clear(); holder()
i = outer(); known["i"] = id(i); watch.note(i, "i"); events.clear(); del i; gc.collect(); step("a function that holds itself")
watch.add(FUNC, 1, bad)


def e(): pass


step("an error")
e.__defaults__ = (1,); watch.note(e, "e"); known["e"] = id(e); step("an error, defaults"); print(e.__defaults__)
del e; step("an error at the end")
watch.clear(FUNC, 1); watch.clear(FUNC, 0)


def e(): pass


del e; step("without watchers")

# --- code objects ---


def on_code(event, c, what, _):
    events.append(f"{'destroy' if event else 'create'}({c}, {what})")


print("id", watch.add(CODE, 0, on_code))
c = watch.newcode("file", "name", 7); step("made by C")
watch.note(c, "c"); del c; step("end")
c = compile("def f(): pass\ndef g():\n    class A: pass\n", "m.py", "exec"); events.sort(); step("compile")
exec(c, {}); step("exec makes none")
del c; events.sort(); step("end")
c = on_code.__code__.replace(co_name="other", co_qualname="other", co_filename="x"); step("replace")
del c; step("end")
watch.add(CODE, 1, bad)
c = watch.newcode("file", "name", 7); step("an error"); watch.note(c, "c"); del c; step("an error at the end")
watch.clear(CODE, 1); watch.clear(CODE, 0)
c = watch.newcode("file", "name", 7); del c; step("without watchers")

# --- the usual display of an error makes functions that are not told of ---

sys.unraisablehook = sys.__unraisablehook__
real, sys.stderr = sys.stderr, io.StringIO()
watch.add(FUNC, 0, bad)
def e(): pass
e.__defaults__ = (1,)
del e
watch.clear(FUNC, 0)
said, sys.stderr = sys.stderr.getvalue(), real
print([cut(x) for x in said.splitlines() if "ignored" in x])
