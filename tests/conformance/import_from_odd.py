# `from m import x` where the names, the `__spec__` or the `__all__` of a module are not what they usually are.
import os
import subprocess
import sys
import tempfile
import types

sys.dont_write_bytecode = True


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
        print("  ", type(e).__name__, e, repr(getattr(e, "name", None)), repr(getattr(e, "path", None)))
    names.pop("__builtins__", None)
    # `"".join`: for a name of `__all__` of a subclass of `str`, the key is that object in CPython, a plain text here
    print("  ", sorted(("".join(k), v if not isinstance(v, types.ModuleType) else "MODULE") for k, v in names.items()))


class S(str):
    def __repr__(self): return "S!"
    def __str__(self): return "s-str"
    def __format__(self, f): return "s-fmt"


# names that are instances of a subclass of `str`
m = types.ModuleType("n"); m.__name__ = S("nn"); sys.modules["n"] = m
tried("from n import z")
sys.modules["nn.z"] = 5
tried("from n import z")
m.__path__ = []
tried("from n import w")
sys.modules["s-fmt.w"] = 8
tried("from n import w")
m = types.ModuleType("o"); m.__file__ = S("/o"); sys.modules["o"] = m
tried("from o import z")
m.__name__ = 3
tried("from o import z")
m = types.ModuleType("q"); m.__path__ = []; m.aa = 1; sys.modules["q"] = m
m.__all__ = [S("aa")]
tried("from q import *")
m.__all__ = 3
tried("from q import *")
for given in (3, "ab", {"x": 1}, iter(["x", 4]), (c for c in [S("x")]), b"ab"):
    try:
        print(__import__("q", fromlist=given).__name__)
    except BaseException as e:
        print(type(e).__name__, e)

# a module without `__spec__` is asked for it; `_initializing` is what is true
m = module("a", x=1); del m.__spec__
tried("import a")
tried("from a import x")
tried("from a import nothing")
m.__file__ = "/f"
tried("from a import nothing")


class Spec:
    _initializing = 1
    def __getattr__(self, n): print("  spec", n); raise AttributeError(n)


class Interrupted:
    def __getattr__(self, n): print("  interrupted", n); raise KeyboardInterrupt(n)


class Truth:
    def __bool__(self): print("  bool"); raise ValueError


m = module("b"); m.__file__ = "/b"; m.__spec__ = Spec()
tried("from b import nothing")
Spec._initializing = [1]
tried("from b import nothing")
m.__spec__ = Interrupted()
tried("from b import nothing")
tried("import b")
Spec._initializing = Truth(); m.__spec__ = Spec()
tried("from b import nothing")


# a class of modules that sees what it is asked
class G(types.ModuleType):
    def __getattribute__(self, n):
        print("  get", n)
        return super().__getattribute__(n)


g = G("g"); sys.modules["g"] = g
tried("from g import z")
g.__path__ = []
tried("from g import z")
tried("from g import *")

# the text of a module
for gone in ((), ("__loader__",), ("__spec__",), ("__name__",), ("__spec__", "__loader__", "__name__")):
    for given in ({}, {"__file__": "/x"}, {"__loader__": 3}, {"__spec__": 0}):
        m = module("r", **given)
        for k in gone:
            delattr(m, k)
        print(gone, given)
        print(repr(m))
m = types.ModuleType("k"); m.__file__ = None
print(m)
m.__spec__ = 0; m.__loader__ = 4
print(m)
del m.__file__
print(m)
m.__spec__ = 7
try:
    print(m)
except AttributeError as e:
    print(e)

# the list grows while it is read
with tempfile.TemporaryDirectory() as d:
    sys.path.insert(0, d)
    os.mkdir(d + "/pack")
    for name, text in (("__init__", "__all__ = ['a']\n"), ("a", "import pack\npack.__all__.append('b')\n"), ("b", "")):
        with open(f"{d}/pack/{name}.py", "w") as f:
            f.write(text)
    tried("from pack import *")
    # `importlib` starts while a module is being loaded, which asks for itself: it is said to be there in part, and no more when it has ended
    for name, text in (("ca", "import importlib.util\nimportlib.util.find_spec('json')\nbusy = __spec__._initializing\ntry:\n    import cb\nexcept ImportError as e:\n    said = str(e)\n"), ("cb", "from ca import later\n")):
        with open(f"{d}/{name}.py", "w") as f:
            f.write(text)
    import ca
    print(ca.busy, ca.said.replace(d, ""), ca.__spec__._initializing, os.__spec__._initializing, hasattr(sys.__spec__, "_initializing"))
    sys.stdout.flush()
    # ... whatever becomes of the module meanwhile
    begin = "import importlib.util, sys\nimportlib.util.find_spec('json')\n"
    for name, text in (("lazy1", "class L(type(sys)): pass\nl = L(__name__); l.__spec__ = __spec__; l.__file__ = '/l'; sys.modules[__name__] = l\n"),
                       ("lazy2", "first = sys.modules[__name__]; l = type(sys)(__name__); l.first = first; sys.modules[__name__] = l\n"),
                       ("lazy3", "sys.kept = sys.modules[__name__]; 1 / 0\n")):
        with open(f"{d}/{name}.py", "w") as f:
            f.write(begin + text)
        code = {"lazy1": "import lazy1; print(lazy1.__spec__._initializing)\ntry:\n  from lazy1 import no\nexcept ImportError as e: print(e)",
                "lazy2": "import lazy2; print(lazy2.first.__spec__._initializing, lazy2.__spec__)",
                "lazy3": "import sys\ntry:\n  import lazy3\nexcept ZeroDivisionError as e: print(e, sys.kept.__spec__._initializing)"}[name]
        subprocess.run([sys.executable, "-c", "import sys; sys.path.insert(0, sys.argv[1])\n" + code, d])
    # what a program put into `sys.modules` before `importlib` starts, and its own `__spec__`, stay as they are
    subprocess.run([sys.executable, "-c", """if 1:
        import sys
        class Slots: __slots__ = ()
        class Own: pass
        own = Own()
        for name, spec in (("m0", 0), ("m1", Slots()), ("m2", own)):
            sys.modules[name] = m = type(sys)(name); m.__spec__ = spec
        sys.modules["gone"] = None
        sys.modules["number"] = 3
        import importlib.util, threading
        importlib.util.find_spec("json")
        t = threading.Thread(target=print, args=("thread",)); t.start(); t.join()
        print(vars(own), importlib.util.__name__)
        """])
