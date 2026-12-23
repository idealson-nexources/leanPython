# weak references to bound methods, and the identity of these
import functools
import gc
import sys
import weakref


class C:
    def __init__(self, n=0): self.n = n
    def m(self, *args): return self.n, args
    @classmethod
    def c(cls): return cls.__name__
    def __repr__(self): return f"C({self.n})"


def told(name): return lambda ref: print("end of", name, ref() is None)


o = C(1)
print(weakref.ref(o.m)() is None)
m = o.m
r = weakref.ref(m, told("m"))
print(r() is m, r() == o.m, r()(5), r() is o.m)
print(weakref.ref(m) is weakref.ref(m), weakref.getweakrefcount(m), len(weakref.getweakrefs(m)))
other = o.m
del m
print(r(), other(6))

# identity
print(o.m is o.m, o.m == o.m, hash(o.m) == hash(o.m), [].append is [].append, C.c is C.c, C.m is C.m)
a, b = o.m, o.m
print(a is a, a is b, id(a) == id(a), id(a) == id(b), a in [b], [a].index(b), {a: 1}[b])

# functions of the interpreter
items = [1]
app = items.append
r = weakref.ref(app, told("append"))
r()(2)
print(items, r() is app)
del app
print(r() is None)
for x in len, dict.fromkeys, C.c, [].append: print(weakref.ref(x)() is None, end=" ")
print()
for x in [].__len__, str.upper, int.__add__, dict.__dict__["fromkeys"], C.__dict__["c"]:
    try: print(type(weakref.ref(x)()).__name__)
    except TypeError as error: print(error)

# containers of weak references
known = weakref.WeakSet()
keep = [C(i).m for i in range(5)]
for x in keep: known.add(x)
known.add(C(9).m)
print(sorted(x()[0] for x in known), keep[2] in known, C(2).m in known)
del keep[1:3], x
print(sorted(x()[0] for x in known), len(known))
values = weakref.WeakValueDictionary(first=keep[0], second=keep[1])
data = weakref.WeakKeyDictionary({keep[0]: "zero"})
print(sorted(values), data[keep[0].__self__.m], values["second"]())
keep.clear()
print(sorted(values), len(data), len(known))

# the usual register of listeners: the method lives where it was put, or with its object
class Source:
    def __init__(self): self.refs = []
    def connect(self, f): self.refs.append(weakref.WeakMethod(f) if hasattr(f, "__self__") else weakref.ref(f))
    def send(self, *args): return [f(*args) for f in (r() for r in self.refs) if f is not None]
source = Source()
listener = C(3)
source.connect(listener.m)
kept = C(4).m
source.connect(kept)
print(source.send("x"))
del listener
print(source.send("y"))
del kept
print(source.send("z"))

# a proxy
m = C(5).m
p = weakref.proxy(m)
print(p("a"), p.__self__, p.__func__ is C.m)
del m
try: p("b")
except ReferenceError as error: print(error)

# the method belongs to a cycle
class Told:
    def __init__(self, name): self.name = name; self.call = self.m; self.other = (self.m,)
    def m(self): return self.name
    def __del__(self): print("del", self.name, refs[self.name]() is None)
refs = {}
def cycle(name):
    x = Told(name)
    refs[name] = weakref.ref(x.call, told(name))
    print(refs[name]() is x.call, refs[name]())if name == "never" else print(refs[name]() is x.call)
    return weakref.ref(x.other[0], told(name + " in tuple"))
second = cycle("cycle")
print(refs["cycle"]()() , second()())
gc.collect()
print(refs["cycle"](), second())

# the reference is garbage too: no callback
def lost():
    x = C(7)
    x.f = x.m
    x.ref = weakref.ref(x.f, told("never told"))
lost()
print(gc.collect() > 0)

# brought back
class Back:
    def __init__(self): self.f = self.m
    def m(self): return "back"
    def __del__(self): saved.append(self)
saved = []
r = weakref.ref(Back().f)
gc.collect()
print(len(saved), r(), saved[0].f(), weakref.ref(saved[0].f)() is saved[0].f)

# while the method is running, and in frames
def inside(f):
    r = weakref.ref(f)
    def again(): return r() is f
    return again(), r()(1), sys._getframe().f_locals["f"] is f
print(inside(C(8).m))
class Late:
    def m(self, ref):
        global held
        held = None
        gc.collect()
        return ref() is None, ref
held = Late().m
print(held(weakref.ref(held))[0])
part = functools.partial(C(6).m, 1)
r = weakref.ref(part.func)
print(part(2), r() is part.func)
del part
print(r())

# many
def many(n):
    ms = [C(i).m for i in range(n)]
    ends = []
    rs = [weakref.ref(f, lambda r, i=i: ends.append(i)) for i, f in enumerate(ms)]
    del ms[::2]
    f = None
    alive = sum(r() is not None for r in rs)
    ms.reverse()
    return alive, len(ends), [r()()[0] for r in rs if r() is not None] == list(range(1, n, 2)), all(x is y() for x, y in zip(reversed(ms), rs[1::2]))
print(many(2000))
