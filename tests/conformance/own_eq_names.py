# Names in globals, builtins, attributes, classes and arguments, where a key of the dict is an object that says itself what it is equal to.
import types

log = []
class Never(str):
    def __eq__(self, other): log.append("eq"); return False
    __hash__ = str.__hash__
class Always(str):
    def __eq__(self, other): return True
    __hash__ = str.__hash__
class Fails(str):
    def __eq__(self, other): raise ValueError("eq " + str.__str__(self))
    __hash__ = str.__hash__
class Plain(str):
    pass
class Dying(str):
    def __del__(self): pass
class NotText:
    def __init__(self, s): self.s = s
    def __repr__(self): return "<" + self.s + ">"
    def __hash__(self): return hash(self.s)
    def __eq__(self, other): return other == self.s
class Other(NotText):
    def __eq__(self, other): return False
    __hash__ = NotText.__hash__
kinds = Never, Always, Fails, Plain, Dying, NotText, Other

def show(what, f, *a):
    del log[:]
    try: r = f(*a)
    except BaseException as e: r = f"{type(e).__name__}: {e}"
    print("  ", what, r)

def keys(d): return [(type(k).__name__, v) for k, v in d.items() if type(k) is not str or k in ("x", "len")]

for K in kinds:
    print(K.__name__)
    # names of a module
    def run(src, **more):
        g = {K("x"): 1, **more}
        g["__builtins__"] = {"print": print, "len": len}
        exec(src, g)
        del g["__builtins__"]
        return keys(g)
    show("load", run, "y = x")
    show("store", run, "x = 2")
    show("delete", run, "del x")
    show("function", run, "def f():\n    global x\n    x = 5\n    return x\ny = f()")
    show("function del", run, "def f():\n    global x\n    del x\nf()")
    show("except", run, "try: 1 / 0\nexcept Exception as x: pass" if K is not Fails else "x")
    def built():
        g = {"__builtins__": {K("len"): lambda a: "mine"}}
        exec("r = len('abc')", g)
        return g["r"]
    show("builtins", built)
    def local(src):
        d = {K("x"): 1}
        exec(src, {"x": "global"}, d)
        return keys(d), d.get("y")
    show("locals load", local, "y = x")
    show("locals store", local, "x = 2")
    show("locals delete", local, "del x")

    # attributes of instances and modules
    class C: pass
    def inst(f):
        o = C()
        o.__dict__[K("x")] = 1
        return f(o), keys(o.__dict__)
    def put(o): o.x = 2
    def drop(o): del o.x
    show("get", inst, lambda o: o.x)
    show("getattr", inst, lambda o: getattr(o, "x", "none"))
    show("hasattr", inst, lambda o: hasattr(o, "x"))
    show("set", inst, put)
    show("del", inst, drop)
    def inst2(f):
        o = C2()
        o.__dict__[K("x")] = lambda *a: "own"
        return f(o)
    class C2:
        def x(self): return "class"
    show("method", inst2, lambda o: o.x())
    def mod(f):
        m = types.ModuleType("m")
        m.__dict__[K("x")] = 1
        return f(m), keys(m.__dict__)
    show("module get", mod, lambda o: o.x)
    show("module set", mod, put)
    show("module del", mod, drop)
    def star():
        m = types.ModuleType("m")
        m.__dict__[K("__getattr__")] = lambda n: "asked " + n
        return m.y
    show("module __getattr__", star)

    # classes
    def cls(f):
        T = type("T", (), {K("x"): 1})
        return f(T), keys(T.__dict__)
    show("class get", cls, lambda T: T.x)
    show("class set", cls, put)
    show("class del", cls, drop)
    show("class of instance", cls, lambda T: T().x)
    show("class of instance, twice", cls, lambda T: [getattr(T(), "x", "none") for _ in range(2)])
    def base():
        T = type("T", (), {K("x"): 1})
        class U(T): x = 2
        class V(U):
            def f(self): return super(U, self).x
        return U.x, V().f()
    show("super", base)
    def below():
        class A: x = 1
        T = type("T", (A,), {K("x"): 2})
        return T.x, T().x
    show("base", below)
    def special():
        T = type("T", (), {K("__len__"): lambda s: 3})
        return len(T())
    show("special", special)
    def slots():
        T = type("T", (), {K("__slots__"): ("a",)})
        return hasattr(T(), "__dict__")
    show("slots", slots)

    # default values of arguments given by name only
    def f(*, x=0): return x
    f.__kwdefaults__ = {K("x"): 1}
    show("kwdefaults", f)

# more than eight names: another table
for K in kinds:
    d = {f"n{i}": i for i in range(20)}
    def f():
        d[K("new")] = 1
        d["new"] = 2
        d[K("n7")] = "own"
        return len(d), d["n7"], d["new"], [k for k in d if d[k] == 2]
    show(K.__name__, f)

# the class of the key gets its `__eq__`, or loses it, later
class Late(str): pass
class Below(Late): pass
d = {Late("k"): 1, Below("m"): 2}
print(d["k"], d["m"], "k" in d)
Late.__eq__ = lambda s, o: False
Late.__hash__ = Below.__hash__ = str.__hash__
print("k" in d, "m" in d, d.get("k"))
del Late.__eq__
print("k" in d, "m" in d, d.get("k"))
class Mixin:
    def __eq__(self, other): return False
    __hash__ = str.__hash__
class Mixed(Late): pass
d = {Mixed("k"): 1}
print("k" in d)
Mixed.__bases__ = (Late, Mixin)
print("k" in d)
Mixed.__bases__ = (Mixin, Late)
print("k" in d)
Mixed.__bases__ = (Late,)
print("k" in d)

# `__eq__` that changes the dict it is called from
class Clears(str):
    __hash__ = str.__hash__
    def __eq__(self, other):
        if other == "k" and dict.__len__(d) < 50: d.pop(next(iter(d)), None); d["more", len(d)] = 1
        return NotImplemented
d = {Clears("k"): 1, "a": 2}
print(d.get("k"), sorted(map(repr, d)))
d = {Clears("k"): 1, "a": 2}
d["k"] = 3
print(sorted(map(repr, d.items())))
class Grows(str):
    __hash__ = str.__hash__
    def __eq__(self, other):
        for i in range(30): d[i] = i
        return str.__eq__(self, other)
d = {Grows("k"): 1, "a": 2}
print(d.pop("k"), len(d), "a" in d)
d = {Grows("k"): 1, "a": 2}
d["k"] = 5
print(len(d), [v for k, v in d.items() if type(k) is Grows])

# positional-only parameters given by name, in the order of the parameters
def p(a, b, /, c=0): return a, b, c
show("positional only", lambda: p(b=1, a=2))
show("positional only", lambda: p(1, 2, **{Plain("a"): 5}))
show("positional only", lambda: p(1, 2, **{Never("a"): 5}))
show("positional only", lambda: p(1, 2, **{Always("a"): 5}))
class Shown(str):
    def __str__(self): return "shown"
show("unexpected", lambda: p(1, 2, **{Shown("zz"): 5}))
show("twice", lambda: p(1, 2, 3, **{Shown("c"): 5}))
def kw(a=0, **k): return a, [(type(x).__name__, v) for x, v in k.items()]
show("format", lambda: "{x}".format(**{Never("x"): 1}))
show("format", lambda: "{x}".format(**{Never("x"): 1, "x": 2}))
