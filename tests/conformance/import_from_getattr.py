# What `from m import x` asks of a module that has `__getattr__` (PEP 562), and in which order.
import sys
import types


def module(name, **given):
    m = types.ModuleType(name)

    def __getattr__(n):
        print("  asked", name, n)
        if n in given:
            return given[n]
        raise AttributeError(n)

    m.__getattr__ = __getattr__
    sys.modules[name] = m
    return m


def tried(text):
    print(text)
    names = {}
    try:
        exec(text, names)
    except BaseException as e:
        print("  ", type(e).__name__, e, getattr(e, "path", None), getattr(e, "name_from", None))
    names.pop("__builtins__", None)
    shown = repr(sorted(names.items(), key=lambda p: p[0]))  # before `print` writes: the text of a module may ask it too
    print("  ", shown)


module("lazy", x=5, y=6)
tried("from lazy import x")
tried("from lazy import x, y as z")
tried("from lazy import nothing")
tried("import lazy; lazy.x")

# with `__path__` it is a package: the names of the list are asked, then a submodule is looked for
module("pack", __path__=[], x=5)
tried("from pack import x")
tried("from pack import nothing")
module("pack.sub", w=1)
tried("from pack import sub")
tried("import pack.sub as s; print(type(s).__name__)")
m = module("real", x=5)
m.__path__ = []
tried("from real import x")
tried("from real import nothing")

# the star
module("star", __all__=["x", "y"], x=1, y=2)
tried("from star import *")
module("starred", __path__=[], __all__=["x"], x=1)
tried("from starred import *")
module("badall", __path__=[], __all__=["x", 3], x=1)
tried("from badall import *")
module("plain").a = 1
tried("from plain import *")

# by the function
print(__import__("lazy", fromlist=["x"]).__name__)
print(__import__("pack", fromlist=["x", "nothing"]).__name__)
try:
    __import__("pack", fromlist=["x", 3])
except TypeError as e:
    print(e)

# a name that changes: the submodule is that of `__name__`
m = module("named", __path__=[])
m.__name__ = "other"
tried("from named import nothing")
m = module("nameless", __path__=[])
del m.__name__
tried("from nameless import nothing")
del m.__getattr__
tried("from nameless import nothing")

# an error that is no AttributeError goes on
m = module("angry")


def angry(n):
    print("  asked angry", n)
    raise ValueError(n)


m.__getattr__ = angry
tried("from angry import x")


# an instance of a subclass, and an object that is no module
class Lazy(types.ModuleType):
    def __getattr__(self, n):
        print("  asked Lazy", n)
        if n == "x":
            return 7
        raise AttributeError(n)


sys.modules["sub"] = Lazy("sub")
tried("from sub import x")
tried("from sub import nothing")


class Thing:
    __file__ = "/thing.py"
    __name__ = "thing"

    def __getattr__(self, n):
        print("  asked Thing", n)
        raise AttributeError(n)


sys.modules["thing"] = Thing()
tried("from thing import nothing")
m = module("placed")
m.__file__ = "/placed.py"
tried("from placed import nothing")
m.__file__ = 3
tried("from placed import nothing")
