# The names that `type.__new__` looks for: given by objects that say themselves what they are equal to, and set while the class is made.
import gc


class Key(str):
    """Equal to what it is told, and says when it is asked."""
    def __new__(cls, text, equal=True, log=None):
        k = str.__new__(cls, text)
        k.equal, k.log = equal, log
        return k
    def __eq__(self, other):
        if self.log is not None and str(other) not in self.log: self.log.append(str(other))
        return self.equal and str.__eq__(self, other)
    __hash__ = str.__hash__


def show(what, f):
    try: print(what, f())
    except Exception as e: print(what, type(e).__name__, e)


def eq(self, other): return "eq"
def init_subclass(cls, **k): print("  init_subclass", cls.__name__, k)
def getitem(cls, k): return cls.__name__, k
def new(cls, *a): print("  new", cls.__name__, a); return object.__new__(cls)
def getattribute(self, name): return "got " + name
def set_attr(self, name, value): print("  set", name)
def finish(self): print("  del")


plain = {"a": 1, "b": 2}
special = {"__eq__": eq, "__init_subclass__": init_subclass, "__class_getitem__": getitem, "__new__": new, "__module__": "somewhere", "__qualname__": "Else.where",
           "__doc__": "text"}


def look(X):
    x = X(1)
    print(" ", x == 1, X.__hash__, X["k"], X.__module__, X.__qualname__, X.__doc__, X.a, X.b)
    type("Sub", (X,), {}, z=1)


# where the key that must be asked comes: before the others, among them, after them, and for each of the names
for equal in True, False:
    print("equal", equal)
    look(type("X", (), {Key("other", equal): 0, **plain, **special}))
    look(type("X", (), {**plain, **special, Key("other", equal): 0}))
    look(type("X", (), {**plain, **{Key(k, equal): v for k, v in special.items()}, **{k: v for k, v in special.items() if not equal}}))
    items = list(special.items())
    for i in range(len(items)):
        ns = dict(plain)
        for j, (k, v) in enumerate(items): ns[Key(k, equal) if i == j else k] = v
        if not equal: ns[items[i][0]] = items[i][1]
        look(type("X", (), ns))

# all names that are looked for are asked for
log = []
names = ["__slots__", "__new__", "__init_subclass__", "__class_getitem__", "__eq__", "__hash__", "__classcell__", "__classdictcell__", "__qualname__", "__module__",
         "__getattribute__", "__setattr__", "__delattr__", "__del__", "__doc__"]
type("X", (), {Key(n, False, log): None for n in names} | {"__module__": "m"})
print(sorted(set(names) - set(log)))


class Fails(str):
    def __eq__(self, other): raise ValueError(str(other))
    __hash__ = str.__hash__


for n in "__slots__", "__qualname__", "__module__", "__new__", "__init_subclass__", "__class_getitem__", "__eq__", "__doc__", "__classcell__":
    show(n, lambda: type("X", (), {Fails(n): None}).__name__)
show("two", lambda: type("X", (), {Fails("__doc__"): None, "a": 1, Fails("__qualname__"): None, Fails("__slots__"): ()}))


# set by a descriptor when it learns its name, by the class above, by the metaclass
class Setter:
    def __init__(self, **k): self.k = k
    def __set_name__(self, owner, name):
        for k, v in self.k.items(): setattr(owner, k, v)


class Above:
    def __init_subclass__(cls, **k):
        for name, v in k.items(): setattr(cls, name, v)


class Meta(type):
    def __new__(m, name, bases, ns, **k): return super().__new__(m, name, bases, ns)
    def __init__(c, name, bases, ns, **k):
        super().__init__(name, bases, ns)
        for name, v in k.items(): setattr(c, name, v)


def made(k):
    class A: s = Setter(**k)
    class B(Above, **k): pass
    class C(metaclass=Meta, **k): pass
    return A, B, C


for X in made({"__eq__": eq, "__hash__": lambda self: 5}): print(X() == 1, hash(X()))
for X in made({"__eq__": eq}): print(X() == 1, hash(X()) == 5, X.__hash__ is object.__hash__)
for X in made({"__getattribute__": getattribute}): print(X().anything)
for X in made({"__setattr__": set_attr}): X().a = 1
for X in made({"__delattr__": lambda self, name: print("  delete", name)}): del X().a
for X in made({"__del__": finish}):
    x = X()
    del x
for X in made({"__new__": lambda cls: 5}): print(X())
for X in made({"__class_getitem__": classmethod(getitem)}): print(X[1])
for X in made({"__init_subclass__": classmethod(init_subclass)}):
    try: type(X)("Sub", (X,), {})
    except Exception as e: print(type(e).__name__, e)
for X in made({"__doc__": "later", "__module__": "later", "__qualname__": "Later"}): print(X.__doc__, X.__module__, X.__qualname__)


# a class derived from `str` whose `__eq__` comes that way: keys of it are asked
def base(kind, never):
    if kind == 0:
        class S(str): s = Setter(__eq__=never, __hash__=str.__hash__)
    elif kind == 1:
        class S(Above, str, __eq__=never, __hash__=str.__hash__): pass
    elif kind == 2:
        class S(str, metaclass=Meta, __eq__=never, __hash__=str.__hash__): pass
    else:
        class S(str): pass
        S.__eq__, S.__hash__ = never, str.__hash__
    return S


for kind in range(4):
    S = base(kind, lambda self, other: False)
    class T(S): pass
    print(len({S("k"): 1, "k": 2}), {S("k"): 1}.get("k"), len({T("k"): 1, "k": 2}), len({"k": 1, T("k"): 2}))
    globals()["name"] = 0
    exec("print(name)", {T("name"): 1, "name": 2})


# slots with the names that come last
class Slots: __slots__ = "__doc__", "a"
print(type(Slots.__doc__).__name__, Slots().a if hasattr(Slots(), "a") else "no a", "__dict__" in Slots.__dict__)
show("conflict", lambda: type("X", (), {"__slots__": ("a",), "a": 1}))
show("conflict", lambda: type("X", (), {Key("a"): 1, "__slots__": ("a",)}))
show("no conflict", lambda: type("X", (), {Key("a", False): 1, "__slots__": ("a",)}).__slots__)
gc.collect()


# `__module__` of a class is what its dict holds
class Prop:
    __module__ = property(lambda self: "of the object")
class Number: __module__ = 5
class Same(Prop): pass
def inside():
    class A: __module__ = 7
    class B: __module__ = "builtins"
    class C: __module__ = "elsewhere"
    return A, B, C
for X in (Prop, Number, Same, *inside()):
    print(X, type(X.__module__).__name__, X().__module__, repr(X()).split(" at ")[0])
Prop.__module__ = "given"
print(Prop, Prop.__module__, Prop().__module__)
ns = {}
exec("class A: pass\nclass B:\n class C: pass", ns)
for X in ns["A"], ns["B"].C: print(X, X.__module__, X().__module__)
import typing, types, functools, io, collections
for X in (types.FunctionType, types.BuiltinFunctionType, types.MethodType, typing.TypeAliasType, typing.TypeVar, functools.partial, type(functools.lru_cache(len)), io.StringIO,
          collections.deque, collections.OrderedDict, object, type, int):
    print(X, X.__module__)
