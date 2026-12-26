import truth
from truth import Bool, Map, Seq, Bare, Own, Bind, is_true, is_not, get, generic, look

def show(name, f):
    try: r = f()
    except BaseException as e: r = f"{type(e).__name__}: {e}"
    print(name, r)

class SubBool(Bool): pass
class PyBool(Bool):
    def __bool__(self): return not super().__bool__()
class BadBool(Bool):
    def __bool__(self): return 3
class PyLen(Map):
    def __len__(self): return 2
class LenOnly(Bool):
    def __len__(self): return 0
class NoneBool(Bool): __bool__ = None
class Attrs(Bool):
    def __getattr__(self, n): return "asked " + n
class All(Bool):
    def __getattribute__(self, n): return "all " + n
class Slots(Bool): __slots__ = ("one", "x")
for c in Bool, Map, Seq, Bare, SubBool, PyBool, BadBool, PyLen, LenOnly, NoneBool:
    for n in 0, 1, 5, -1:
        o = c(n)
        show(f"{c.__name__}({n})", lambda: bool(o))
        show("  not", lambda: not o)
        show("  if", lambda: "yes" if o else "no")
        show("  C", lambda: is_true(o))
        show("  C not", lambda: is_not(o))
for c in Bool, SubBool, Attrs, All, Slots, Own:
    o = c(3)
    print("--", c.__name__)
    for n in "zero", "one", "hidden", "lost", "plain", "plus", "missing", "own", "é", "__class__", "x":
        for f in get, generic, look:
            def one():
                r = f(o, n)
                return type(r[1]).__name__ if f is look and n == "plus" else type(r).__name__ if n in ("plus", "plain") else type(r) if n == "plain" else (r[0], type(r[1])) if n == "plain" else r
            show(f"{f.__name__} {n}", lambda: str(one()).split(" object at")[0])
    show("not a name", lambda: get(o, 5))
s = SubBool(1)
s.one = "in the instance"
print(get(s, "one"), generic(s, "one"), look(s, "one"), s.one)
SubBool.one = property(lambda self: "data")
print(get(s, "one"), generic(s, "one"), look(s, "one"), s.one)
print(get(SubBool(2), "plus")(4), [get(Bool(i), "plus")(1) for i in range(3)])
SubBool.__bool__ = lambda self: False
print(bool(s), is_true(s))
del SubBool.__bool__
print(bool(s), is_true(s))
