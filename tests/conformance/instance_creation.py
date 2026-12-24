# How instances are made: `__new__` and `__init__` of all kinds, and the values of `__slots__`
import copy
import pickle


def tell(f, *a, **k):
    try:
        r = f(*a, **k)
    except Exception as e:
        print(type(e).__name__, e)
    else:
        print(type(r).__name__, getattr(r, "seen", "-"), r if isinstance(r, (int, str, tuple, list)) else "")


# ---- what `__new__` and `__init__` get, and what comes of what they give
class New:
    def __new__(cls, *a, **k):
        self = object.__new__(cls)
        self.seen = [("new", cls.__name__, a, k)]
        return self


class Both(New):
    def __init__(self, *a, **k): self.seen.append(("init", a, k))


class Other(New):
    def __new__(cls, *a): return Both(*a) if a else super().__new__(cls)
    def __init__(self): self.seen.append("other")


class Sub(Both):
    def __init__(self, a, /, b=2, *, c=3): self.seen.append((a, b, c))


class Child(Both):
    def __new__(cls, *a): return Sub(*a)


class Wrong(New):
    def __init__(self, *a): return a or None


class Built(New):
    __init__ = dict.update


class Bound(New):
    __init__ = staticmethod(lambda *a: print("static", a))


class Called(New):
    class init:
        def __call__(self, *a): print("called", a)
    __init__ = init()


for c in New, Both, Other, Sub, Child, Wrong, Built, Bound, Called:
    tell(c)
    tell(c, 1)
    tell(c, 1, c=2)


class Late:
    """`__new__` gives the class another `__init__`."""
    def __new__(cls, *a):
        cls.__init__ = lambda self, *a: setattr(self, "seen", ("late", a))
        return super().__new__(cls)

    def __init__(self, *a): self.seen = "early"


tell(Late, 1)
tell(Late, 2)

# ---- `object.__new__` and its complaints
class Plain: pass
class Init:
    def __init__(self, *a): self.seen = a
class ABCish(metaclass=__import__("abc").ABCMeta):
    @__import__("abc").abstractmethod
    def f(self): pass
class Done(ABCish):
    def f(self): pass


tell(Plain); tell(Plain, 1); tell(Plain, a=1); tell(Init, 1, 2); tell(ABCish); tell(Done); tell(Done, 1)
tell(object.__new__); tell(object.__new__, 1); tell(object.__new__, Plain, 1); tell(object.__new__, Init, 1)
tell(object.__new__, int); tell(object.__new__, type("I", (int,), {})); tell(object.__new__, ABCish); tell(object, 1)
tell(object.__new__, type("Mixed", (Plain, dict), {}))


# ---- subclasses of built-in classes, whose `__init__` may take other arguments
class Text(str):
    def __init__(self, o="", *more, **k): self.seen = (o, more, k)
class Quiet(str): pass
class Number(int):
    def __new__(cls, *a, **k): return super().__new__(cls, *a, **k)
class Row(tuple):
    def __new__(cls, *a): return tuple.__new__(cls, a)
class Items(list):
    def __init__(self, *a): super().__init__(a); self.seen = len(self)


tell(Text); tell(Text, "a"); tell(Text, b"\xc3\xa9", "utf-8"); tell(Text, b"a", encoding="ascii")
tell(Quiet); tell(Quiet, 5); tell(Quiet, b"a", encoding="ascii"); tell(Quiet, 5, x=1); tell(Quiet, b"a", "ascii", "strict", 4)
tell(Number, "12"); tell(Number, "12", base=8); tell(Number, 1, 2, 3); tell(Row, 1, 2); tell(Items, 1, 2, 3)
tell(str.__new__, int); tell(str.__new__, 5); tell(str.__new__); tell(int.__new__, bool, 1); tell(str.__new__, Quiet, "q")


# ---- slots: any order, any of them, those of the bases, with a `__dict__` and with one of another kind
class A: __slots__ = ("c", "a", "b")
class B(A): __slots__ = ("e", "d")
class C(B): pass
class D(dict): pass


def show(o): return [getattr(o, n, None) for n in "abcde"]


for order in "abc", "cba", "bed", "e", "d", "eabcd":
    for cls in B, C:
        o = cls()
        for i, n in enumerate(order): setattr(o, n, [i])
        twin = copy.copy(o)
        o.a = 1
        del o.a
        print(order, cls.__name__, show(o), show(twin), show(pickle.loads(pickle.dumps(twin))))
        try: del o.a
        except AttributeError as e: print(e)
o = C()
o.b = 1
o.x = 2
o.__dict__ = D(y=3)
o.e = 4
o.a = 5
print(show(o), type(o.__dict__).__name__, vars(o), o.y)
o.__dict__ = {"z": 6}
o.d = 7
print(show(o), type(o.__dict__).__name__, vars(o))
for o, n in (A(), "d"), (A(), "x"), (B(), "__class__"):
    try: setattr(o, n, 1)
    except (AttributeError, TypeError) as e: print(type(e).__name__, e)
try: A.a.__set__(5, 1)
except TypeError as e: print(e)


# ---- a name written along each way: slots, properties, descriptors, `__setattr__`
class Watch:
    def __set__(self, o, v): print("set", v)
class Half:
    def __get__(self, o, c): return "half"
class Written:
    __slots__ = ("p", "q")
    w = Watch()
    h = Half()
    k = 1
    @property
    def r(self): return 1
class Free(Written): pass
class Loud(Free):
    def __setattr__(self, n, v): print("loud", n); super().__setattr__(n, v)


for cls in Written, Free, Loud:
    o = cls()
    for n in "pqwhkrz":
        try: exec(f"o.{n} = 5")
        except AttributeError as e: print(cls.__name__, e)
    print([getattr(o, n, None) for n in "pqhkrz"])


# ---- one far down the bases, asked for from both ends
base = type("K", (), {"__slots__": ("v",)})
classes = [base]
for i in range(30): classes.append(type(f"K{i}", (classes[-1],), {"__slots__": ()}))
o = classes[-1]()
o.v = 1
print(o.v, [isinstance(o, c) for c in classes[::7]], isinstance(o, A), [issubclass(c, classes[9]) for c in classes[::5]], issubclass(classes[-1], object))
