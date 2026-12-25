# msgspec-release.py WAY N (msgspec 0.23.0): classes that stay after a decoder's type was refused. CPython: 0 of N for each way. From test_failed_recursive_type_releases_field_types
import gc, sys, types, weakref, msgspec
from typing import TypedDict, Optional, NamedTuple
way, n = sys.argv[1], int(sys.argv[2])
SRC = {
"recursive": "class A(TypedDict, total=False):\n first: Custom\n child: 'B'\n bad: list | tuple\nclass B(TypedDict):\n parent: A\n",
"self": "class A(TypedDict, total=False):\n first: Custom\n child: 'A'\n bad: list | tuple\n",
"flat": "class A(TypedDict, total=False):\n first: Custom\n bad: list | tuple\n",
"good": "class A(TypedDict, total=False):\n first: Custom\n child: 'B'\nclass B(TypedDict):\n parent: A\n",
"noconvert": "class A(TypedDict, total=False):\n first: Custom\n child: 'B'\n bad: list | tuple\nclass B(TypedDict):\n parent: A\n"}
def one(i):
    name = f"tmp_{i}"; m = types.ModuleType(name); sys.modules[name] = m
    exec("from typing import TypedDict\nclass Custom: pass\n" + SRC[way], m.__dict__)
    if way != "noconvert":
        try: msgspec.convert({}, m.A)
        except TypeError: pass
    r = weakref.ref(m.Custom); a = weakref.ref(m.A); del sys.modules[name]; return r, a
rs = [one(i) for i in range(n)]
for _ in range(3): gc.collect()
def mem(): return int(next(l for l in open("/proc/self/status") if l.startswith("VmRSS")).split()[1])
print(way, "Custom alive", sum(r() is not None for r, _ in rs), "A alive", sum(a() is not None for _, a in rs), "of", n)
c = next((r() for r, _ in rs if r() is not None), None)
if c is not None: print("  held by", [(type(x).__name__, str(x)[:60]) for x in gc.get_referrers(c) if type(x).__name__ != "frame"][:6], "count", sys.getrefcount(c))
if n >= 1000: print("  MB", mem() // 1024, file=sys.stderr)
