# What the scopes of annotations in a class look names up in: `type X = …`, bounds, constraints and parameters of generic functions.
import gc, sys, types, weakref

known = "global"
class D(dict):
    def __missing__(self, key):
        if key.startswith("unknown"): return "missing " + key
        raise KeyError(key)
class Plain(dict): pass
class Get(dict):
    def __getitem__(self, key):
        return "asked" if key == "known" else dict.__getitem__(self, key)
class Mapping:
    def __init__(self): self.d = {}
    def __getitem__(self, k):
        if k.startswith("unknown"): return "mapped " + k
        return self.d[k]
    def __setitem__(self, k, v): self.d[k] = v
    def __delitem__(self, k): del self.d[k]
    def keys(self): return self.d.keys()

def show(what, f):
    try: r = f()
    except BaseException as e: r = f"{type(e).__name__}: {e}"
    print("  ", what, r)

def metas(make):
    class M(type):
        @classmethod
        def __prepare__(m, *a, **k): return make()
        def __new__(m, name, bases, ns, **k):
            return type.__new__(m, name, bases, dict(ns.d) if isinstance(ns, Mapping) else ns)
    class Dropping(M):
        def __new__(m, name, bases, ns, **k):
            ns = dict(ns.d) if isinstance(ns, Mapping) else dict(ns)
            print("   cell:", type(ns.pop("__classdictcell__", None)).__name__)
            return type.__new__(m, name, bases, ns)
    class Changing(M):
        def __new__(m, name, bases, ns, **k):
            ns = dict(ns.d) if isinstance(ns, Mapping) else dict(ns)
            ns["known"] = "of the metaclass"
            return type.__new__(m, name, bases, ns)
    return M, Dropping, Changing

for make in dict, D, Plain, Get, Mapping:
    print(make.__name__)
    for M in metas(make):
        print("  ", M.__name__)
        try:
            class Z(metaclass=M):
                own = "in the class"
                type A = known
                type B = unknown1
                type C = own
                type E = unknown2
                def f[T: known, *U, **P](self): pass
                class Inner[V: (own, known)]: pass
                type In[W: own] = (W, own)
                seen = []
                for a in (A, C) + ((B,) if make in (D, Mapping) else ()):
                    try: seen.append(a.__value__)
                    except NameError as e: seen.append(str(e))
                type Late = (after, known)
        except Exception as e:
            print("  ", type(e).__name__, e)
            continue
        show("seen", lambda: Z.seen)
        for n in "A", "B", "C", "E", "In":
            show(n, lambda: getattr(Z, n).__value__)
        show("late", lambda: Z.Late.__value__)
        Z.after = "added"
        show("late", lambda: Z.Late.__value__)
        Z.known = "changed"
        show("late", lambda: Z.Late.__value__)
        show("bound", lambda: Z.f.__type_params__[0].__bound__)
        show("constraints", lambda: Z.Inner.__type_params__[0].__constraints__)
        show("in a function", lambda: Z.In.__type_params__[0].__bound__)
        print("  ", sorted(k for k in Z.__dict__ if "cell" in k or "classdict" in k))

# the cell itself
class Keep(type):
    def __new__(m, name, bases, ns, **k):
        global cell
        cell = ns.get("__classdictcell__")
        print(list(ns), type(cell).__name__, cell.cell_contents is ns)
        c = super().__new__(m, name, bases, ns)
        print(cell.cell_contents is ns, cell.cell_contents == dict(c.__dict__), "__classdictcell__" in ns)
        return c
class K(metaclass=Keep):
    x = 1
    def f[T](self): return __class__
class L(metaclass=Keep):
    type A = int
cell.cell_contents = {"int": "mine"}
print(L.A.__value__)
class Bad(type):
    def __new__(m, name, bases, ns, **k):
        ns["__classdictcell__"] = 5
        return super().__new__(m, name, bases, ns)
def bad():
    class X(metaclass=Bad): pass
show("not a cell", bad)
show("not a cell", lambda: type("X", (), {"__classcell__": 5}))
show("a cell", lambda: sorted(type("X", (), {"__classdictcell__": types.CellType(1)}).__dict__))

# locals() in the body
class Body:
    type A = int
    d = locals()
    print(sorted(d), d["__classdict__"] is d)
    d["more"] = 3
    type B = more
print(Body.more, Body.B.__value__, Body.A.__value__)

# a scope in a scope, in a function with a variable of the same name
def outer():
    x = "of the function"
    class A:
        type P = x
        class B:
            type Q = x
            def g[T: x](self): pass
            x = "of B"
        x = "of A"
    return A.P.__value__, A.B.Q.__value__, A.B.g.__type_params__[0].__bound__
print(outer())

# nothing stays
class Tracked: pass
def leak(M):
    class Z(metaclass=M):
        t = Tracked()
        type A = t
        def f[T: t](self): pass
    Z.A.__value__
    return weakref.ref(Z), weakref.ref(Z.t)
for make in dict, D, Mapping:
    M = metas(make)[0]
    refs = leak(M)
    gc.collect()
    print([r() for r in refs])
def failed():
    t = Tracked()
    try:
        class Z:
            u = t
            type A = u
            def f[T: u](self): pass
            1 / 0
    except ZeroDivisionError: pass
    return weakref.ref(t)
r = failed()
gc.collect()
print(r())
