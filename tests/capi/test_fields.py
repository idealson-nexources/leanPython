import gc, weakref
from fields import look, make, method

f = make(7)
print(f(), look(f))
i = method(f)
kind, a, b = look(i)
print(kind, a is f, b is f, look(a))
class A: g = f; m = i
for x in A.g, A.m, A().g, A.__dict__["m"]:
    r = look(x); print(r[0], r[1] if r[0] == "C" else r[1] is f)
kind, a, b = look(A().m); print(kind, a is f, type(b) is A, A().m(), A.m())
def p(a, b=2, *, c=3): pass
print(look(p))
def q(a: int) -> str: pass
print(look(q)); q.__annotations__ = {"a": "b"}; print(look(q)); q.__module__ = "other"; print(look(q)[1])
# the method holds its function, and a cycle through it ends
def g(): pass
w = weakref.ref(g); i = method(g); look(i); del g; gc.collect(); print(w() is not None, look(i)[1] is w()); del i; gc.collect(); print(w())
def g(): pass
g.me = method(g); look(g.me); w = weakref.ref(g); del g; gc.collect(); print(w())
# what C code reads after a change, when its block was kept from an earlier look
def h(): pass
for m in "one", 3, None, "two": h.__module__ = m; h.__annotations__ = {"r": m}; print(look(h))
