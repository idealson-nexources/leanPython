# The lookup of `object` on a class (`object.__getattribute__(C, name)`): the class is an object like others, whose own dict gives what it holds as it is.
# The built-in classes that are static have theirs elsewhere.
class M(type):
    meta = 1
    @property
    def prop(cls): return "prop of " + cls.__name__
class C(metaclass=M):
    x = 1
    def f(self): pass
    @property
    def p(self): return 2
    @classmethod
    def k(cls): pass
    __slots__ = ("s",)
class D(C): y = 3
class E(Exception): z = 4
import datetime, collections, functools, itertools
def show(f, *a):
    try: r = f(*a); print("  ", type(r).__name__, r if isinstance(r, (int, str)) else "")
    except Exception as e: print("  ", type(e).__name__, e)
for c, names in [(int, ["real", "from_bytes", "__add__", "__name__", "__dict__", "__doc__", "mro", "__mro__", "nothing", "bit_length", "__module__", "__class__", "__new__", "__qualname__", "__flags__"]), (C, ["x", "f", "p", "k", "s", "meta", "prop", "__name__", "__module__", "__dict__", "__doc__", "__slots__", "nothing"]),
                 (D, ["x", "y", "meta", "__module__", "__doc__"]), (E, ["z", "args", "__doc__"]), (type, ["mro", "__name__", "real", "__call__"]), (object, ["__eq__", "__doc__", "__init__", "__class__"]), (M, ["meta", "prop", "mro"]),
                 (datetime.date, ["year", "today", "min"]), (collections.OrderedDict, ["fromkeys", "move_to_end"]), (functools.partial, ["func"]), (itertools.count, ["__next__"]), (list, ["append"]), (dict, ["fromkeys"]), (str, ["maketrans", "join"]), (BaseException, ["args"]), (OSError, ["errno"])]:
    for n in names:
        print(c.__name__, n); show(object.__getattribute__, c, n); show(type.__getattribute__, c, n) if n not in ("__dict__", "__doc__") else None
for f in (lambda: object.__getattribute__(C, 1), lambda: object.__setattr__(C, "x", 1), lambda: object.__delattr__(C, "x"), lambda: object.__setattr__(int, "x", 1), lambda: super(M, C).__getattribute__("x"), lambda: super(type, C).__getattribute__("x"), lambda: object.__getattribute__(int, "__abstractmethods__"),
          lambda: super(type, int).__getattribute__("real"), lambda: object.__dir__(int)[:0], lambda: super(type, C).x): show(f)
class Meta(type):
    def __getattribute__(cls, n): return super(type, cls).__getattribute__(n)
class K(metaclass=Meta): a = 1; f = lambda self: 1; b = property(lambda s: 1)
for n in "a", "f", "b", "mro", "c", "__name__": show(getattr, K, n)
