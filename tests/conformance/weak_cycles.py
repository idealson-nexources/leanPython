# A weak reference that the program holds does not keep a cycle alive, whatever way the cycle takes: attributes, items, class.
import collections
import gc
import weakref

gc.disable()


def say(name, *refs):
    gc.collect()
    print(name, *("gone" if r() is None else "alive" for r in refs))


class Plain: pass
class Dict(dict): pass
class List(list): pass
class Set(set): pass
class Ordered(collections.OrderedDict): pass
class Default(collections.defaultdict): pass
class Deque(collections.deque): pass
class Slots: __slots__ = "me", "__weakref__"
class Ref(weakref.ref): pass


def attribute(cls, ref=weakref.ref):
    x = cls(); x.me = x
    return ref(x)

def item(cls):
    x = cls(); x["me"] = x
    return weakref.ref(x)

def element(cls):
    x = cls(); x.append(x)
    return weakref.ref(x)

for c in Plain, Dict, List, Set, Ordered, Default, Deque, Slots: say("attribute " + c.__name__, attribute(c))
for c in Dict, Ordered, Default: say("item " + c.__name__, item(c))
for c in List, Deque: say("element " + c.__name__, element(c))
say("subclass of ref", attribute(Dict, Ref), attribute(Plain, Ref))


def member():
    x = Set(); x.add(x.__iter__); y = Plain(); y.s = x; x.add(y)
    return weakref.ref(x), weakref.ref(y)
say("member", *member())

def instance_of_class():
    class K: pass
    K.me = K()
    return weakref.ref(K.me), weakref.ref(K)
say("class", *instance_of_class())

def reference_in_class():
    class K(Dict): pass
    x = K(); K.r = weakref.ref(x); K.p = weakref.proxy(x); x["k"] = K
    K.me = x
    return K.r, weakref.ref(K)
say("reference in the class", *reference_in_class())

def two():
    a, b = Dict(), List(); a["b"] = b; b.append(a)
    return weakref.ref(a), weakref.ref(b)
say("two", *two())

def chain(n):
    xs = [Dict() for _ in range(n)]; rs = [weakref.ref(x) for x in xs]
    for x, y in zip(xs, xs[1:] + xs[:1]): x["next"] = y
    return rs
rs = chain(1000)
print(sum(r() is not None for r in rs)); gc.collect(); print(sum(r() is not None for r in rs))

# tables of weak references
table = weakref.WeakValueDictionary(); keys = weakref.WeakKeyDictionary(); some = weakref.WeakSet()
def fill():
    for i in range(100):
        x = Dict(); x["me"] = x; x.i = i; table[i] = x; keys[attribute(Slots)()] = i
        y = Plain(); y.me = y; some.add(y)
fill(); print(len(table), len(some)); gc.collect(); print(len(table), len(keys), len(some))

# callbacks are called, with a reference that is dead already
def called():
    x = Dict(a=1); x["me"] = x
    return weakref.ref(x, lambda r: print("callback", r() is None))
r = called(); say("with a callback", r)

# finalizers find the content; an object that comes back is whole, its weak references are not
class Final(Dict):
    def __del__(self): print("finalizer", sorted(self), self["me"] is self)
class Back(Dict):
    def __del__(self): back.append(self)
back = []
def one(cls):
    x = cls(a=1); x["me"] = x; x.b = 2
    return weakref.ref(x)
r = one(Final); say("finalizer", r)
r = one(Back); say("comes back", r)
x = back.pop(); print(sorted(x), x["me"] is x, x.b, weakref.ref(x)() is x)
x.clear(); del x; back.clear()

# what is alive stays whole, whoever holds it
def held(x): return weakref.ref(x)
kept = [Dict(a=[1]), List([1, 2]), Set([3]), Plain(), Deque([4])]
rs = [held(x) for x in kept]
for x in kept: x.me = x
kept[0]["me"] = kept[0]
gc.collect(); print([r() is x for r, x in zip(rs, kept)], rs[0]()["a"], list(rs[1]()), list(rs[2]()), list(rs[4]()))
def only_class():
    class K(Dict): x = 5
    return K(a=1)
o = only_class(); r = weakref.ref(o); gc.collect(); print(r() is o, r().x, r()["a"], type(r()).__name__)
# held by nothing but the weak reference's own cycle, after having been held for some collections
many = [Dict(i=i) for i in range(6000)]
for x in many: x["me"] = x
rs = [weakref.ref(x) for x in many]
for _ in range(3): gc.collect()
print(all(r() is x for r, x in zip(rs, many)), sum(r()["i"] for r in rs))
del many[1000:], x; gc.collect(); print(sum(r() is not None for r in rs), sum(r()["i"] for r in rs[:1000]))
del many; gc.collect(); print(sum(r() is not None for r in rs))
gc.collect(); print(gc.collect())
