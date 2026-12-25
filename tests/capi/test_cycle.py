# An object that refers to itself, once seen by C, must end when nothing holds it any more, and what it holds; and must stay, at its address, as long as C has it.
import collections, contextvars, functools, gc, io, itertools, operator, sys, types, weakref
import cycle

class A: pass
class Slots: __slots__ = "a", "me", "__weakref__"

# each makes an object that is in a cycle and holds `a`
def function(a):
    def f(*x): a; f
    return f
def by_another(a):
    def g(): f
    def f(*x): a; g
    return f
def by_default(a):
    l = [a]
    def f(*x, l=l): pass
    l.append(f); return f
def by_keyword(a):
    l = [a]
    def f(*x, k=l): pass
    l.append(f); f.__defaults__ = l, ; return f
def by_attribute(a):
    def f(*x): pass
    f.me = f; f.a = a; return f
def cell(a): return function(a).__closure__[1]
def a_list(a): l = [a]; l.append(l); return l
def two_lists(a): l = [a]; m = [l]; l.append(m); return l
def a_tuple(a): l = [a]; t = (l, 1); l.append(t); return t
def a_dict(a): d = {1: a}; d[2] = d; return d
def a_set(a): b = A(); b.a = a; b.s = {b}; return b.s
def frozen(a): b = A(); b.a = a; b.s = frozenset([b]); return b.s
def instance(a): b = A(); b.a = a; b.me = b; return b
def slots(a): b = Slots(); b.a = a; b.me = b; return b
def in_c(a): l = [a]; b = cycle.Open(l); l.append(b); return b
def method(a): b = A(); b.a = a; b.m = types.MethodType(lambda s: 0, b); return b.m
def c_method(a): l = [a]; l.append(l.append); return l[1]
def of_tuple(a): l = [a]; l.append((l,).index); return l[1]
def wrapper(a): l = [a]; l.append(l.__len__); return l[1]
def wrapper_of_c(a): l = [a]; b = cycle.Open(l); l.append(b.look); return l[1]
def a_property(a):
    class C: p = property(function(a))
    C.p.fget.c = C; return C.p
def static(a): f = function(a); s = staticmethod(f); f.s = s; return s
def classm(a): f = function(a); s = classmethod(f); f.s = s; return s
def generator(a):
    def g(): a; me; yield 1; yield 2
    me = g(); next(me); return me
def coroutine(a):
    async def g(): a; me; await other()
    @types.coroutine
    def other(): yield 1
    me = g(); me.send(None); return me
def async_generator(a):
    async def g(): a; me; yield 1
    me = g(); return me
def a_frame(a):
    def g(): a; f; yield 1
    f = g(); next(f); return f.gi_frame
def module(a): m = types.ModuleType("m"); m.a = a; m.me = m; return m
def partial(a): p = functools.partial(print, a); p.me = p; return p
def cached(a):
    @functools.lru_cache
    def f(*x): return a, f
    f(); return f
def error(a): e = ValueError(a); e.args += e, ; return e
def raised(a):
    try: a.x
    except AttributeError as e: x = e; return x
def view(a):
    class B(bytearray): pass
    b = B(8); b.a = a; b.v = memoryview(b); return b.v
def reference(a): b = A(); f = function(a); b.r = weakref.ref(b, f); f.r = b.r; f.b = b; return b.r
def iterator(a): l = [a, 1]; i = iter(l); l.append(i); return i
def enumerated(a): l = [a, 1]; i = enumerate(l); l.append(i); return i
def zipped(a): l = [a, 1]; i = zip(l, [1]); l.append(i); return i
def mapped(a): l = [a, 1]; i = map(len, l); l.append(i); return i
def chained(a): l = [a, 1]; i = itertools.chain(l, l); l.append(i); return i
def keys(a): d = {1: a}; d[2] = d.keys(); return d[2]
def proxy(a): d = {1: a}; d[2] = types.MappingProxyType(d); return d[2]
def sliced(a): l = [a]; l.append(slice(l, None)); return l[1]
def context(a):
    v = contextvars.ContextVar("v"); c = contextvars.copy_context(); c.run(v.set, [a, c]); return c
def a_super(a):
    class C: held = a
    b = C(); b.s = super(C, b); return b.s
def alias(a): l = [a]; l.append(types.GenericAlias(list, (l,))); return l[1]
def deque(a): d = collections.deque([a]); d.append(d); return d
def ordered(a): d = collections.OrderedDict(a=a); d["me"] = d; return d
def defaulting(a): d = collections.defaultdict(None, a=a); d["me"] = d; return d
def counter(a): d = collections.Counter(); d.a = a; d.me = d; return d
def text(a): b = io.StringIO(); b.a = a; b.me = b; return b
def getter(a): l = [a]; l.append(operator.itemgetter(l)); return l[1]
def space(a): n = types.SimpleNamespace(a=a); n.me = n; return n

kinds = [f for f in list(globals().values()) if type(f) is type(function) and f.__module__ == __name__]
ways = [cycle.look, cycle.back, cycle.take, cycle.as_self, cycle.boxed, cycle.within, cycle.attribute, cycle.weakly]

# seen, and let go
N = 5
for make in kinds:
    out = []
    for way in ways:
        refs = []
        for _ in range(N):
            a = A(); x = make(a); refs.append(weakref.ref(a)); r = way(x); del a, x, r
        gc.collect(); gc.collect(); n = sum(w() is not None for w in refs)
        if n: out.append((way.__name__, n))
    # all of them, twice
    refs = []
    for _ in range(N):
        a = A(); x = make(a); refs.append(weakref.ref(a))
        for way in ways * 2: r = way(x)
        del a, x, r
    gc.collect(); gc.collect(); n = sum(w() is not None for w in refs)
    if n: out.append(("all", n))
    print(make.__name__, out or "ends")

# the frame of a generator that is garbage has a weak reference less in CPython, whoever has it
kinds.remove(a_frame)
# kept by C alone: it stays, with what it holds, at its address, and it is the same object
def keeps(hold, name):
    refs = []; where = []
    for make in kinds:
        a = A(); x = make(a); refs.append(weakref.ref(a)); where.append(hold(x)); del a, x
    for _ in range(3): gc.collect()
    print(name, "gone too soon:", [k.__name__ for k, w in zip(kinds, refs) if w() is None])
    return refs, where
refs, where = keeps(cycle.keep, "kept,")
for i, make in enumerate(kinds):
    x = cycle.again(i)
    if where[i] != cycle.kept(i) or cycle.keep(x) not in (where[i], None): print(make.__name__, "is another object")
    del x
    if i == 0: print(cycle.again(0).__closure__[1].cell_contents is cycle.again(0))
for _ in range(2): gc.collect()
print("gone too soon:", sum(w() is None for w in refs))
cycle.let_go(); gc.collect(); gc.collect(); print("not given back:", [k.__name__ for k, w in zip(kinds, refs) if w() is not None])
# by an object that says so to the collector, and by one that does not
boxes = []
refs, _ = keeps(lambda x: boxes.append(cycle.Open(x)), "in a box,"); boxes.clear(); gc.collect(); gc.collect(); print("not given back:", [k.__name__ for k, w in zip(kinds, refs) if w() is not None])
refs, _ = keeps(lambda x: boxes.append(cycle.Shut(x)), "in a shut box,"); boxes.clear(); gc.collect(); gc.collect(); print("not given back:", [k.__name__ for k, w in zip(kinds, refs) if w() is not None])

# told as a number
for make in lambda a: (a, 1), lambda a: slice(a), lambda a: types.MethodType(function, a), lambda a: {1: a}.values(), lambda a: types.MappingProxyType({1: a}), lambda a: [a], lambda a: a:
    a = A(); x = make(a); w = weakref.ref(a); print(type(x).__name__, cycle.address(x), end=" "); id(x); del a, x; gc.collect(); print(w() is None)

# a collection while C uses what it was given, or what that lends
for make in function, by_default, cell, a_list, two_lists, instance: print(make.__name__, cycle.during(make(A()), gc.collect), cycle.during(make(A()), lambda: (gc.collect(), [[] for _ in range(1000)])[0]))

# the order of what runs at the end, and how many objects were found
def told(make):
    log = []
    class B:
        def __del__(self): log.append("del")
    b = B(); x = make(b); w = weakref.ref(b, lambda _: log.append("weak"))
    cycle.look(x); del b, x; gc.collect(); print(make.__name__, log, w() is None)
for make in function, a_list, cell, instance, generator, in_c, error: told(make)
# brought back by its finalizer, and gone the second time
class Back:
    def __del__(self): saved.append(self.f)
saved = []; b = Back(); b.f = function(b); w = weakref.ref(b.f); cycle.look(b.f); del b; gc.collect()
print(len(saved), w() is None, saved[0].__closure__[1].cell_contents is saved[0]); cycle.look(saved[0]); w = weakref.ref(saved[0]); saved.clear(); gc.collect(); print(len(saved), w() is None)

# memory: functions and lists that hold 100 KB
def rounds(name, make, n, count=6):
    m = []
    for _ in range(count):
        for _ in range(n): cycle.look(make(bytearray(100000 if n < 1000 else 1000)))
        gc.collect(); m.append(cycle.memory())
    grown = m[-1] - m[1]; print(name, "no more" if grown < 8 << 20 else [x >> 20 for x in m])
rounds("functions:", function, 300); rounds("lists:", a_list, 300); rounds("cells:", cell, 300)
