# Which classes have a place for weak references or a dict of their own, their flags, and the size of classes.
import abc, array, asyncio, collections, datetime, functools, re, sys, types, typing, zlib
import weakref, enum, signal
class W: pass
class N: __slots__ = ()
class A(int, W): pass
class B(W, int): pass
class C(tuple, W): pass
class D(bytes, W): pass
class E(int): pass
class F(str, W): pass
class G(int, N): pass
class H(W, tuple): __slots__ = ()
class I(enum.IntEnum): x = 1
class J(str, enum.Enum): x = "1"
class K(A): pass
class L(type, W): pass
def t(f):
    try: return f()
    except Exception as e: return type(e).__name__ + ": " + str(e)
for c, a in (A, (1,)), (B, (1,)), (C, ()), (D, ()), (E, ()), (F, ()), (G, ()), (H, ()), (I, (1,)), (J, ("1",)), (K, ()), (L, ("x", (), {})):
    o = t(lambda: c(*a))
    print(c.__name__, c.__weakrefoffset__, c.__dictoffset__, c.__basicsize__, c.__flags__ & ~(1 << 19), c.__base__.__name__, t(lambda: weakref.ref(o)() is o), c is L or t(lambda: o.__weakref__), "__weakref__" in vars(c), "__dict__" in vars(c), "__weakref__" in dir(c))
print(t(lambda: weakref.ref(signal.SIGINT)))
def s(): 
    class X(tuple, W): __slots__ = ("__weakref__",)
print(t(s))
def s(): 
    class X(int, N): __slots__ = ("a",)
print(t(s))
def s():
    class X(int): __slots__ = ("__weakref__",)
print(t(s))
class A: pass
class B: __slots__ = ("a",)
class B0: __slots__ = ()
class D(dict): pass
class Dw: __slots__ = ("__dict__",)
class I(int): pass
class IS(int): __slots__ = ()
class M(type): pass
class MS(type): __slots__ = ()
class MA(metaclass=M): pass
class E(enum.Enum): x = 1
class X(Exception): pass
class XS(Exception): __slots__ = ()
class AB(abc.ABC): pass
class G(typing.Generic[typing.TypeVar("T")]): pass
class SubB(B): pass
class SubBS(B): __slots__ = ("b",)
NT = collections.namedtuple("NT", "a b")
class TS(tuple): __slots__ = ()
class T2(tuple): pass
class P(typing.Protocol): pass
class Many: exec("\n".join(f"a{i}=1" for i in range(100)))
for c in A, B, B0, D, Dw, I, IS, M, MS, MA, E, X, XS, AB, G, SubB, SubBS, NT, TS, T2, P, Many: print(c.__name__, sys.getsizeof(c), type.__sizeof__(c))
a = A(); a.x = 1
for i in range(50):
    n = "k%d" % i; setattr(a, n, 1)
print(sys.getsizeof(A))
for c in object, int, type, dict, ValueError, types.FunctionType, types.GenericAlias, re.Pattern, array.array, collections.deque, collections.OrderedDict, datetime.date, functools.partial, zlib.compressobj().__class__, asyncio.Future, abc.ABCMeta, enum.EnumType, typing.Any.__class__, functools.partialmethod:
    print(c.__name__, sys.getsizeof(c), c.__flags__ & ~(1 << 19), c.__weakrefoffset__, c.__dictoffset__)
class Called(functools.partial): pass
class Caller(functools.partial):
    def __call__(self): pass
print(Called.__flags__ >> 11 & 1, Caller.__flags__ >> 11 & 1)
