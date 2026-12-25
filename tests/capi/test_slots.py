import slots
class Plain: __slots__ = ("a", "b")
class M(slots.Meta): pass
class C(metaclass=slots.Meta): __slots__ = ("a", "b")
class D(C): __slots__ = ("c",)
class E(D): __slots__ = ()
class F(metaclass=M): __slots__ = ("a",)
G = slots.Meta("G", (), {"__slots__": ("x", "y", "z")})
for c in (Plain, C, D, E, F, G): print(c.__name__, "size, metaclass's basicsize and itemsize, basicsize, members:", slots.members(c))

# the same for the instances: their slots are words of the block
import gc, weakref, sys
class A(slots.Box): __slots__ = ("b", "a")
class B(A): __slots__ = ("c", "é", "__d", "__dict__", "__weakref__")
class P: __slots__ = ()
class C(P, A): __slots__ = ("z",)
for c in A, B, C: print(slots.members(c), c.__basicsize__)
x = B([]); print(hasattr(x, "a"), x.__dict__)
x.a = 1; x.b = [x]; x.c = "t"; setattr(x, "é", 2.5); x.q = 5
print(x.a, x.b[0] is x, x.c, getattr(x, "é"), x.__dict__)
del x.a
try: x.a
except AttributeError as e: print(e)
try: del x.a
except AttributeError as e: print(e)
w = weakref.ref(x); del x; gc.collect(); print(w() is None)
x = B([1]); x.a = [1]; x.c = 3; x.k = 7
print(B.a.__get__(x), type(B.a).__name__, B.a)
class D(slots.Box): __slots__ = ("b", "a")
y = A([]); y.a = 5
try: y.__class__ = D; print(y.a, type(y).__name__)
except TypeError as e: print(e)
try: A.a.__get__(D([]))
except TypeError as e: print(e)
x = B([]); x.a = 1; print(slots.at(x, 0)); slots.at(x, 0, "new"); x.c = [2]; print(x.c, slots.at(x, 0), B.c.__get__(x)); del x.c; print(slots.at(x, 0))
H = slots.Meta("H", (), {"__slots__": ("x", "y")})
h = H(); h.y = [h]; print(slots.at(h, 0), slots.at(h, 1)[0] is h); slots.at(h, 0, 3); print(h.x)
class H2(H): __slots__ = ("w", "__weakref__")
h = H2(); h.w = h.x = h; w = weakref.ref(h); del h; gc.collect(); print(w())
h = H2(); h.w = 5; n = sys.getrefcount(h); h.x = h; print(sys.getrefcount(h) - n)

# below classes whose own fields come first
from collections import deque
for base in object, Exception, StopIteration, OSError, SyntaxError, AttributeError, ExceptionGroup, deque, list, set, bytearray, float, complex, str:
    class A(base): __slots__ = ("a", "b")
    class B(A): __slots__ = ("c",)
    args = ("t", [ValueError()]) if base is ExceptionGroup else ()
    for i in range(20):
        x = B(*args); x.a = [i]; x.c = x; slots.all(x)
        y = A(*args); y.b = i; keep = slots.all(y)
    r = slots.all(x); print(base.__name__, slots.members(B)[3:], slots.members(A)[3:], r[0] is x, r[1:], keep)
    del x, y, r; gc.collect()
