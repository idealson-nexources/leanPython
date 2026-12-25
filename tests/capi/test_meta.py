import gc, weakref
from meta import *

def say(f, *a):
    try: print(f(*a))
    except BaseException as e:
        c = e.__cause__
        print(type(e).__name__, e, *([type(c).__name__, c] if c else []))
    return f

# classes of a metaclass written in C end like the others
print(Meta.__text_signature__, Meta.__doc__)
class Sub(Meta):
    __slots__ = ()
    def hi(cls): return "hi " + cls.__name__
def plain():
    class A(metaclass=Meta): pass
    return A
def holds():
    class A(metaclass=Meta): pass
    more(A).append(A); return A
def instance():
    class A(metaclass=Meta): pass
    A.x = A(); A.x.y = more(A); more(A).append(A.x); return A
def derived():
    class A(metaclass=Meta): pass
    class B(A, metaclass=Sub): __slots__ = ("q",)
    print(B.hi()); more(A).append(B); return B
def numbered():
    class A(metaclass=Meta): pass
    assert address(A) == address(A) == id(A); return A
def ordinary():
    class A: pass
    assert address(A) == id(A) and address(A()); return A
for f in plain, holds, instance, derived, numbered, ordinary:
    r = weakref.ref(f()); gc.collect(); print(f.__name__, r(), ended())
class A(metaclass=Meta): pass
more(A).append(A); gc.collect(); print(more(A)[0] is A, type(A()).__name__); kept_by = more(A); del A; gc.collect(); print(kept_by, ended()); del kept_by; gc.collect(); print(ended())

# exceptions at the wrong place
for M in Before, Left:
    @say
    def statement():
        class A(metaclass=M): pass
        return A
    say(M, "A", (), {})
    class N(M): pass
    say(N, "A", (), {})
class C(metaclass=Calls): pass
print(C[0] if type(C) is tuple else C)

# an allocation that fails
class P(metaclass=Meta): pass
P(); alloc_fails(P); say(P); say(object.__new__, P)

# buffers
for o in b"abcdefgh", memoryview(b"abcdefgh"), memoryview(b"abcdefgh").cast("H"), bytearray(b"abcdefgh"):
    for cast in False, True:
        if cast or getattr(o, "format", "B") == "B":
            v = part(o, 2, 3, cast); print(bytes(v), v.shape, v.nbytes, v.format, v.strides, v.contiguous, v[1], bytes(v[1:]), v.tolist())
v = late(); print(bytes(v), v.obj, v == b"late")
b = bytearray(b"0123456789"); cut(b, 4); print(b, len(b)); b += b"yz"; print(b); cut(b, 0); print(b, b == b"")
b = bytearray(1000); n = b.__sizeof__(); cut(b, 4); print(len(b), b.__sizeof__() == n); b.append(65); print(b)
b = bytearray(b"0123")
for how in range(3):
    take(0, b); take(1, memoryview(b)); say(b.append, 1)
    if how == 1: v = memoryview(b)
    print(give(how & 1)); say(b.append, 1); print(give(1 - (how & 1)))
    if how == 1: say(b.append, 1); v.release()
    b.append(48 + how); print(b)
