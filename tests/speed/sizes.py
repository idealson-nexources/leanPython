"""Bytes of memory for each object of a kind, against CPython; what an object refers to is shared, and not counted.

  sizes.py BIN [KIND…]           CPYTHON=… names the other interpreter (python3.12); kinds: `inst:5`, an instance with 5 attributes; `slots:2`; `dict:20`; `tuple:1`…

Resident memory is read before and after some 100,000 objects are made and put in a list that was there already, so the figures take 1 to 2 bytes more or less.
"""
import os, subprocess, sys

KINDS = """inst:0 400000, inst:2 400000, inst:5 300000, inst:10 200000, slots:2 400000, slots:5 400000, slots:10 300000, tuple:1 1000000, tuple:2 1000000, tuple:5 600000,
list:0 500000, list:1 500000, list:5 500000, list:20 200000, dict:0 400000, dict:5 200000, dict:20 100000, dict:1000 2000, set:0 300000, set:5 200000, set:20 60000,
str:8 1000000, str:20 1000000, str:60 500000, ustr:8 800000, bytes:8 1000000, int 1500000, bigint 1000000, float 1500000, function 300000, closure 300000, method 800000,
property 400000, class:0 20000, class:5 10000, module 100000, generator 100000, weakref 300000"""


def maker(kind, turns):
    """a function that makes one object"""
    k, _, a = kind.partition(":"); n = int(a or 0); names = [f"key_{i}" for i in range(n)]; g = {}
    if k in ("inst", "slots"):
        slots = f" __slots__ = {names}\n" if k == "slots" else ""
        exec(f"class I:\n{slots} def __init__(self):\n" + "".join(f"  self.{x} = None\n" for x in names) + "  pass\n", g); c = g["I"]; return lambda i: c()
    if k in ("tuple", "list"): exec(f"def f(i, x=None): return {'(' if k == 'tuple' else '['}{'x, ' * n}{')' if k == 'tuple' else ']'}", g); return g["f"]
    if k == "class": exec("def f(i):\n class C:\n  pass\n" + "".join(f"  def {x}(self): pass\n" for x in names) + " return C", g); return g["f"]
    if k == "dict":
        def f(i):
            d = {}
            for x in names: d[x] = None
            return d
        return f
    if k == "function":
        def f(i):
            def g(a, b): return a
            return g
        return f
    if k == "closure":
        def f(i):
            def g(a, b): return i
            return g
        return f
    class M:
        def m(self): pass
    if k == "weakref": import weakref; L = [M() for _ in range(turns)]; return lambda i: weakref.ref(L[i])
    x = M(); import types
    return {"set": lambda i: set(names), "str": lambda i: "%0*d" % (n, i), "ustr": lambda i: "é%0*d" % (n - 1, i), "bytes": lambda i: b"%0*d" % (n, i), "int": lambda i: i + 10**6,
        "bigint": lambda i: i + 10**20, "float": lambda i: i + 0.5, "method": lambda i: x.m, "module": lambda i: types.ModuleType("m"), "property": lambda i, g=(lambda s: 1): property(g),
        "generator": lambda i: (y for y in ())}[k]


def measure(kind, n):
    import gc
    resident = lambda: next(int(l.split()[1]) * 1024 for l in open("/proc/self/status") if l.startswith("RssAnon"))
    f = maker(kind, n); L = [None] * n
    for i in range(3): f(i)
    gc.collect(); gc.disable(); a = resident()
    for i in range(n): L[i] = f(i)
    print((resident() - a) / n, flush=True); os._exit(0)


if __name__ == "__main__":
    if sys.argv[1:2] == ["--measure"]: measure(sys.argv[2], int(sys.argv[3]))
    if len(sys.argv) < 2: sys.exit(__doc__)
    from count import ENV, binary
    b = [binary(os.environ.get("CPYTHON", "python3.12")), binary(sys.argv[1])]; kinds = dict(x.split() for x in KINDS.split(","))
    print(f"{'bytes for one':14}{'CPython':>9}{'LeanPython':>12}{'ratio':>7}")
    for k in sys.argv[2:] or kinds:
        c, l = (float(subprocess.run([x, os.path.abspath(__file__), "--measure", k, kinds.get(k, "100000")], env=ENV, stdout=subprocess.PIPE, text=True, check=True).stdout) for x in b)
        print(f"{k:14}{c:9.0f}{l:12.0f}{l / c:7.1f}", flush=True)
