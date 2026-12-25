"""Mappings that look names up in their own way, given to `exec` and `eval`: they, and all the other kinds of namespaces after them."""
import gc
import types


class Missing(dict):
    def __missing__(self, key):
        return "<%s>" % key


class Getitem(dict):
    def __getitem__(self, key):
        if key == "never":
            raise KeyError(key)
        return key.upper()


class Mapping:
    def __init__(self, **kw):
        self.kw = kw

    def __getitem__(self, key):
        return self.kw[key]


def show(what, f):
    try:
        print(what, f())
    except Exception as e:
        print(what, type(e).__name__, e)


# such a mapping as globals, locals and builtins
show("missing", lambda: eval("a, b", Missing(a=1, __builtins__={})))
show("getitem", lambda: eval("a", Getitem(a=1)))
show("never", lambda: eval("never", Getitem()))
show("locals", lambda: eval("a, len", {}, Mapping(a=1, len=2)))
show("locals, no name", lambda: eval("b", {}, Mapping(a=1)))
show("builtins", lambda: eval("a", {"__builtins__": Missing()}))
ns = Missing()
exec("def f(): return there, x\nx = 5", ns)
show("function", ns["f"])


# annotation scopes look names up in the dict of their class
class A:
    n = int
    type B = n
    type C[T: n] = dict[T, n]

    def f[T: n](self) -> n: pass

    def g[T: (n, str)](self): pass


show("alias", lambda: A.B.__value__)
show("generic alias", lambda: (A.C.__value__, A.C.__type_params__[0].__bound__))
show("bound", lambda: A.f.__type_params__[0].__bound__)
show("constraints", lambda: A.g.__type_params__[0].__constraints__)


class Unknown:
    type B = nowhere


show("no such name", lambda: Unknown.B.__value__)
Unknown.nowhere = "from the class"
show("given later", lambda: Unknown.B.__value__)


# the attributes of an object as globals, before and after another dict took their place
class O:
    pass


class Slots:
    __slots__ = "a", "b", "__dict__"


o, s = O(), Slots()
o.x = 1
old = o.__dict__
s.a, s.b, s.c = True, {"y": "from the slots"}, 3
exec("def f(): return x\ndef g(): return y", old)
f, g = old["f"], old["g"]
show("attributes", f)
o.__dict__ = s.__dict__
show("replaced", lambda: (o.c, f()))
show("replaced, no name", g)
s.a = False
s.b = Missing(y=0)
show("replaced, no name", g)
o.__dict__ = Missing(z=1)
show("attributes of a subclass", lambda: (o.z, eval("z, w", o.__dict__)))
show("no attribute", lambda: o.w)


# a function whose attributes are in such a dict
def h(): pass


h.__dict__ = Missing(k=1)
show("function", lambda: (h.k, eval("k, m", h.__dict__), type(h.__dict__).__name__))

m = types.ModuleType("m")
exec("def f(): return v\nv = 1", m.__dict__)
show("module", m.f)


# none of them stays
gone = 0


class Witness:
    def __del__(self):
        global gone
        gone += 1


def make(i, itself):
    k = Missing(i=i, w=Witness())
    exec("def f(): return i, j", k)
    if itself:
        k["me"] = k
    return k["f"]()


calls = [make(i, i % 2) for i in range(50)]
gc.collect()
print("gone", gone, calls[7])


# the same with a finalizer, which runs as soon as nothing refers to the mapping
ended = 0


class Ends:
    def __del__(self):
        global ended
        ended += 1


class EndsMissing(Ends, Missing): pass
class EndsGetitem(Ends, Getitem): pass
class EndsMapping(Ends, Mapping): pass


show("missing", lambda: eval("a, b, (lambda: c)(), [d for i in '12']", EndsMissing(a=1, __builtins__={})))
show("getitem", lambda: eval("a, (lambda: b)()", EndsGetitem(a=1)))
show("never", lambda: eval("(lambda: never)()", EndsGetitem()))
show("locals", lambda: eval("a, len", {}, EndsMapping(a=1, len=2)))
show("locals, no name", lambda: eval("b, a", {}, EndsMissing(a=1)))
show("builtins", lambda: eval("a, (lambda: b)()", {"__builtins__": EndsMissing()}))
print("ended", ended)
ns = EndsMissing()
exec("x = 5; y = there", ns)
print(ns["x"], ns["y"], ended)
del ns
print("ended", ended)
ns = EndsMissing()
exec("def f(): return there, x\nx = 5\ntype X = nowhere\ndef g[T: bound](): pass", ns)
show("function", ns["f"])
show("alias", lambda: ns["X"].__value__)
show("bound", lambda: ns["g"].__type_params__[0].__bound__)
f = types.FunctionType(compile("other", "f", "eval"), ns)
show("function made by hand", f)
del ns, f
gc.collect()
print("ended", ended)


class Meta(type):
    def __prepare__(name, bases): return EndsMissing(known="in the class")


class Z(metaclass=Meta):
    type Seen = there
    type Later = there
    seen = Seen.__value__, known


show("body of a class", lambda: Z.seen)
show("after it", lambda: Z.Later.__value__)
print("ended", ended)
