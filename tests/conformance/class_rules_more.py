# Sizes of classes with `Generic` among their bases, bases that cannot be hashed, `classmethod` without its `__init__`, the state of an exception.
import typing
T = typing.TypeVar("T")
G = typing.Generic
def s(c): print(c.__name__, c.__base__.__name__, c.__basicsize__, c.__dictoffset__, c.__weakrefoffset__, c.__itemsize__)
class I(int): pass
class S(int): __slots__ = ()
class P: pass
class Q: __slots__ = ("a", "b")
class E(OSError): pass
class St(set): pass
class Tu(tuple): pass
class Ty(type): pass
for b in I, S, P, Q, E, St, Tu, Ty, int, set, list, type, OSError, dict, str:
    for sl in None, (), ("x",), ("__dict__",), ("__weakref__",):
        for bases in (G[T], b), (b, G[T]), (P, b), (b, P):
            d = {} if sl is None else {"__slots__": sl}
            try: c = __import__("types").new_class("C", bases, {}, lambda n: n.update(d))
            except TypeError as e: print(e); continue
            print([getattr(x, "__name__", x) for x in bases], sl, end=" "); s(c)
class M(type):
    def __eq__(s, o): return s is o
for K in M, type:
    class A(metaclass=K): pass
    class B(A): pass
    try: K("C", (A, B), {})
    except TypeError as e: print(e)
class CM(classmethod):
    def __init__(s, *a): pass
class SM(staticmethod):
    def __init__(s, *a): pass
for K in CM, SM:
    c = K(3)
    class A: f = c
    for t in (lambda: A.f, lambda: A().f, lambda: A.f(), lambda: c.__func__, lambda: c.__wrapped__, lambda: c.__isabstractmethod__, lambda: repr(c)[:20], lambda: c.__get__(None, A), lambda: vars(c)):
        try: print(t())
        except Exception as e: print(type(e).__name__, e)
    print("-")
class E(Exception): pass
def r(e): return e.__reduce__()[1:]
x = E(1); print(r(x)); x.__dict__; print(r(x)); x = E(1); vars(x); print(r(x)); x = E(); hasattr(x, "a"); print(r(x)); dir(x); print(r(x))
x = E(1); x.add_note("a"); print(r(x)); x = E(1)
x = KeyError(1);
try: raise x
except KeyError: print(r(x))
