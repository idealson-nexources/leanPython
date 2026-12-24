import gc
import re
import sys
import threading
import weakref
from direct import *


def show(f, *a, **k):
    try:
        r = f(*a, **k)
        return type(r).__name__ if isinstance(r, (Box, Heap, Plain, Bad)) else r
    except RecursionError as e:
        return type(e).__name__, str(e)
    except BaseException as e:
        c = e.__cause__
        return type(e).__name__, re.sub('at 0x[0-9a-f]+', 'at', str(e)), type(c).__name__, str(c), e.__suppress_context__


print("constructors")
for t in Box, Heap, Plain:
    print(t.__name__, [show(objs, t), show(objs, t, 1), show(objs, t, *range(8)), show(t, 1, value=2), show(ways, 3, t, 1, {"value": 2}), show(ways, 3, t, 1, {})])
    print([show(ways, i, t, 7) for i in range(15)])
print([show(ways, i, Box, 7, {"other": 1}) for i in (3, 12, 13)])
print([objs(Box, x).get() is x for x in (gc, [], print)], counts())
print(objs(type, 5), objs(type, Box), show(objs, type, 1, 2), objs(type, "New", (Box,), {}).__mro__[1:3], show(objs, type))
print(show(objs, Bare), show(objs, SubList), objs(SubList, "abc"), type(objs(SubList, "abc")), objs(int, "12"), objs(dict, [(1, 2)]), show(objs, 5))

print("words not kept")
counts()
for how in range(7):
    print(how, show(objs, Bad, how), show(Bad, how), show(ways, 7, Bad, how), show(ways, 3, Bad, how, {}), counts())

print("classes of Python")
class P(Box):
    pass
class Q(Box):
    def __init__(self, *a): super().__init__("mine"); self.a = a
class R(Heap):
    def __new__(cls, *a): return a
print(objs(P, 3).get(), objs(Q, 3).get(), objs(Q, 3).a, objs(R, 3), type(objs(P)).__name__)
P.__init__ = lambda self, *a: None
print(objs(P, 3).get(), show(objs, P, 1, 2, 3))
del P.__init__
print(objs(P, 3).get(), show(objs, P, 1, 2, 3))
class Meta(type):
    def __call__(cls, *a): return "made by the metaclass", a
class S(Box, metaclass=Meta): pass
print(objs(S, 1), objs(Meta, "X", (), {}).__name__)

print("slots that change")
H = heap()
print(objs(H, 3).get(), H)
H.__init__ = lambda self, *a: print("init", a)
print(objs(H, 3).get(), objs(H, 1, 2).get())
del H.__init__
print(objs(H, 3).get() if "__init__" in dir(H) else None)
H.__new__ = lambda cls, *a: ("new", a)
print(objs(H, 3), ways(9, H, 1))
del H.__new__
print(show(objs, H, 3) if sys.version_info < (3, 12) else 0)
H = heap(); h = H(4); H.get = lambda self: "patched"
print(meth(0, h, "get"), meth(5, h, "one", 1))
vars_ = [o for o in gc.get_referents(H.__dict__) if type(o) is dict][0] if gc.get_referents(H.__dict__) else {}
vars_["one"] = lambda self, x: "through the dict"
if vars_: import ctypes; ctypes.pythonapi.PyType_Modified(ctypes.py_object(H))
print(meth(5, h, "one", 1), attr(h, "one")(1)); del vars_["one"], vars_["get"]; ctypes.pythonapi.PyType_Modified(ctypes.py_object(H))
print(show(meth, 5, h, "one", 1), show(attr, h, "get"))

print("recursion")
print(show(objs, Deep), show(Deep), show(objs, Calls()), show(Calls().down))
def down(n):
    return objs(Box, n) if n == 0 else objs(down, n - 1)
print(down(50).get())

print("methods")
b = Box("v")
for name in "get", "one", "many", "kw", "fast", "fastkw", "cls", "stat", "null", "both", "none":
    print(name, [show(meth, i, b, name, 1) for i in range(9)])
p = P("p")
print(meth(0, p, "get"), meth(7, p, "one", 1))
p.get = lambda: "own"
print(meth(0, p, "get"), attr(p, "get")(), meth(4, p, "get"))
P.one = lambda self, x: ("class", x)
print(meth(1, p, "one", 1), meth(1, p, "one", (1,)), meth(5, p, "one", 1), attr(p, "one")(2))
class G(Box):
    def __getattr__(self, name): return name * 2
    def many(self, *a): return "G", a
print(attr(G(), "xy"), meth(1, G(), "many", 1), probe(G(), "z", 3))

print("bound functions")
f = attr(b, "one")
print(f(2), f.__self__ is b, f.__name__, f.__doc__, attr(b, "get").__doc__, f == b.one, hash(f) == hash(b.one), type(f), f.__qualname__, repr(f).split(" at ")[0])
print([inside(b, n) for n in ("get", "one", "many", "fast", "cls")])
c = Box(); c2 = weakref.ref(c)
f = attr(c, "get"); del c
print(f(), c2() is not None); del f; print(c2())
counts()
for i in range(5):
    c = Box(); c.__init__(attr(c, "get"))
del c; gc.collect(); print(counts())
for i in range(5):
    c = Box(); l = [attr(c, "one"), attr(c, "get")]; l.append(l); c.__init__(l)
del c, l; gc.collect(); print(counts())
print(b in gc.get_referents(attr(b, "get")), [type(x).__name__ for x in gc.get_referrers(b) if type(x).__name__ == "builtin_function_or_method"])

print("names that are not there")
print(probe(b, "prepare", 1000), probe(b, "get", 1000), probe(p, "prepare", 10), probe(5, "x", 10), probe([], "append", 10), probe(Box, "no", 3), probe(Box, "get", 3))
for o in b, p, Heap(1), Plain(), Box, 5:
    t, v, tb = fetched(o, "missing")
    print(t.__name__, v, v.args, v.name, v.obj is o, tb, v.__context__, v.__cause__, v.__suppress_context__, v.__traceback__)
try:
    attr(b, "nope")
except AttributeError as e:
    print(e, e.name, e.obj is b, e.__traceback__.tb_lineno > 0, e.__context__)
    try: attr(b, "again")
    except AttributeError as e2: print(e2, e2.__context__ is e)
    print(fetched(b, "context")[1].__context__ is e)
print(show(attr, b, "é"), show(attr, b, "x" * 400) == ("AttributeError", "'direct.Box' object has no attribute '%s'" % ("x" * 400), "NoneType", "None", False))
c = Box(); w = weakref.ref(c)
v = fetched(c, "gone")[1]; del c
print(w() is v.obj); del v; print(w())

print("tables")
d = {}
def adapt_(x, proto=Box): return adapter(d, x, proto)
print(adapt_(1), adapt_("a"), adapt_(b))
d[int, Box] = int; d[str, Box] = b
print([adapt_(1), adapt_("a") is b, adapt_(b), adapter(d, 1, int)] , [adapt_(1), adapt_("a") is b, adapt_(b), adapter(d, 1, int)])
d[int, Box] = float; print(adapt_(1)); del d[int, Box]; print(adapt_(1), adapt_("a") is b)
d.clear(); print(adapt_("a")); d[str, Box] = "text"; print(adapt_("a"), adapt_("a")); d.update({(str, Box): 5}); print(adapt_("a"))
b2 = Box("held"); d[str, Box] = b2; w = weakref.ref(b2); del b2
print(adapt_("a").get(), adapt_("a").get()); d[str, Box] = None; print(w(), adapt_("a"))
for i in range(300):
    k = type("K%d" % i, (), {}); x = k()
    if adapt_(x) is not ...: print("wrong", i)
    d[k, Box] = i
    if adapt_(x) != i: print("wrong", i)
    if i % 2: del d[k, Box]
    if i % 3 == 0: d = {}
    if i % 50 == 0: gc.collect()
n = {1: Box, True + 1: Box, -3: b, 10 ** 12: Box}
print([look(n, i) is n.get(i, ...) for i in (0, 1, 2, 3, -1, -3, 10 ** 12, 1.0, True, False) for j in "ab"])
n[0] = b; print(look(n, 0) is b, look(n, False) is b, look(n, 0.0) is b)
class E:
    def __hash__(self): return hash(77)
    def __eq__(self, o): return o == 77
n = {E(): Box}; print(look(n, 77), look(n, 77), look({77: Box}, E()))
ns = {}
exec("x = 1", ns); print(look(ns, "x")); exec("x = 2", ns); print(look(ns, "x"))

print("texts")
for x in 0, 7, -7, 10, 2 ** 30 - 1, 2 ** 30, -2 ** 30, 2 ** 60 - 1, 2 ** 60, -2 ** 90, "", "a", "abc", "é", "ab\0c", "\u20ac", True, None, 1.5, (), (1,), [], [0], b"", b"x":
    print(texts(x))
class I(int):
    def __str__(self): return "I"
class T(str): pass
print(texts(I(5)), texts(T("sub")), type(texts(T("sub"))[0]), type(texts("abc")[0]))
print([decoded(x) for x in (b"", b"a", b"abc", b"a\0bc", b"abcdefgh\xe9", b"abcdefghi")])

print("closures")
def closure():
    n = 0; l = []; u = None
    def step(x):
        nonlocal n, l
        n += 1; l = l + [n]
        return n, len(l), u
    for i in range(3): print(objs(step, i), objs(Box, step).get() is step, [c.cell_contents if type(c.cell_contents) is int else 0 for c in step.__closure__ if c is not None])
    u = "now"; print(objs(step, 1), n)
    del u
    try: objs(step, 1)
    except NameError as e: print(e)
closure()

print("another thread")
counts()
def seen(x): return seen_.append(x.get() if isinstance(x, Box) else str(x))
seen_ = []
apart(seen); print(seen_, counts())
seen_ = []
ts = [threading.Thread(target=apart, args=(seen,)) for i in range(3)]
for t in ts: t.start()
for t in ts: t.join()
print(sorted(map(str, seen_)), counts())

print("another interpreter")
import _xxsubinterpreters as si
i = si.create(isolated=False)
code = """import sys; sys.path[:0] = %r
import direct as d
b = d.objs(d.Box, 5)
assert b.get() == 5 and d.meth(0, b, "get") == 5 and d.probe(b, "x", 5) == (0, 0) and d.adapter({(int, str): b}, 1, str) is b
try: d.objs(d.Deep)
except RecursionError: pass
else: assert 0
""" % (sys.path,)
print(si.run_string(i, code)); si.destroy(i)
print(objs(Box, 6).get(), adapter({(int, str): b}, 1, str) is b)
print("end")
