"""Mappings that look names up in their own way, given to `exec` and `eval`: they, and all the other kinds of namespaces after them."""
import builtins
import collections
import gc
import sys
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


# in a function too the mapping is asked first, before the names that it holds as such and before the built-in ones
class Raises(dict):
    def __missing__(self, key):
        raise RuntimeError(key)


class Hides(dict):
    def __getitem__(self, key):
        if key.startswith("no"):
            raise KeyError(key)
        return "[%s]" % key


class Plain(dict): pass


show("built-in name", lambda: eval("(lambda: len)()", Missing()))
show("name of the dict", lambda: eval("(lambda: (a, b, len))()", Getitem(a=1)))
show("module code", lambda: eval("a, len", Getitem(a=1)))
show("hidden", lambda: eval("(lambda: (len, nothing))()", Hides(nothing=1)))
show("hidden, built in", lambda: eval("(lambda: none)()", Hides(__builtins__={"none": "built in"}, none=1)))
show("other error", lambda: eval("(lambda: len)()", Raises()))
show("held", lambda: eval("(lambda: a)()", Raises(a=1)))
show("defaultdict", lambda: eval("(lambda: (a, len))()", collections.defaultdict(int)))
show("Counter", lambda: eval("(lambda: (a, len))(), len", collections.Counter()))
show("OrderedDict", lambda: eval("(lambda: (a, len('ab')))()", collections.OrderedDict(a=1)))
show("built-in names", lambda: eval("(lambda: (len, a))()", {"__builtins__": Getitem(len=1), "a": 2}))
show("both", lambda: eval("(lambda: (len, no))()", Hides(__builtins__=Getitem(len=1))))
show("no dict", lambda: eval("(lambda: (len, a))(), len", {"__builtins__": collections.UserDict(len=1, a=2)}))
show("no dict, no name", lambda: eval("(lambda: b)()", {"__builtins__": collections.UserDict(len=1, a=2)}))
show("no mapping", lambda: eval("(lambda: b)()", {"__builtins__": Slots()}))

code = """
def f(k="k"):
    def inner(): return x, len
    class C:
        seen = [x, y] if "seen" not in {} else 0
        def m(self): return x, len
        @staticmethod
        def s[T: x](): return T
    global set_here
    set_here = 1
    return x, len, inner(), C.seen, C().m(), C.s().__bound__, (lambda: x)(), [len for i in (1,)], [*(len for i in (1,))], set_here
def g():
    yield x
    yield len
async def h(): return x, len
def k(a: x = 1, *, b=2) -> x: return a, b, k_
def deleted():
    global x
    x = 1
    del x
    return x
def changed():
    global x
    x += "+"
    return x
type T = (x, len)
type U[V: x] = (V, x, len)
"""


def run(kind, more):
    ns = kind(__name__="m", x="x held", y="y held")
    dict.update(ns, more)
    get = lambda name: dict.__getitem__(ns, name)
    exec(code, ns)
    show("  f", get("f"))
    show("  g", lambda: list(get("g")()))
    show("  h", lambda: get("h")().send(None))
    show("  k", get("k"))
    show("  k", lambda: get("k").__annotations__)
    show("  T", lambda: get("T").__value__)
    show("  U", lambda: (get("U").__type_params__[0].__bound__, get("U").__value__))
    show("  changed", get("changed"))
    show("  deleted", get("deleted"))
    f = types.FunctionType(get("g").__code__, ns)
    show("  by hand", lambda: list(f()))
    show("  code of a module", types.FunctionType(compile("(x, len)", "f", "eval"), ns))
    f = types.FunctionType(compile("0", "f", "eval"), ns)
    f.__code__ = compile("(lambda: (x, len))()", "f", "eval")
    show("  other code", f)
    print("  same", f.__globals__ is ns, get("f").__globals__ is ns, get("f").__builtins__ is builtins.__dict__)


for kind in Plain, Missing, Getitem, Hides, EndsMissing, EndsGetitem:
    print(kind.__name__)
    run(kind, {})
    gc.collect()
print("ended", ended)

# what a class or a module does not find in its own namespace is looked for in the globals as a dict
show("class", lambda: exec("class A: y = there", Missing()))
show("class", lambda: exec("class A: y = len\nprint(A.y)", Missing(print=print, A=0)))
show("class, global", lambda: exec("class A:\n global there\n y = there\nimport builtins\nbuiltins.print(A.y)", Missing()))
show("other locals", lambda: exec("there", Missing(), {}))
show("other locals, global", lambda: exec("global there\nx = there, len\nimport builtins\nbuiltins.print(x)", Missing(), {}))
show("no __build_class__", lambda: exec("class A: pass", {"__builtins__": Plain(), "__name__": "m"}))
show("no __import__", lambda: exec("import sys", {"__builtins__": Plain()}))
show("no function", lambda: exec("import sys", {"__builtins__": Missing()}))


# globals and built-in names are shown as they were given
def given(kind):
    k = kind(globals=globals, sys=sys)
    exec("def f(): return globals(), sys._getframe().f_globals, sys._getframe().f_builtins, sys._getframe().f_builtins\ng = globals()", k)
    f = k["f"]
    a, b, c, d = f()
    print(kind.__name__, a is k, b is k, f.__globals__ is k, k["g"] is k, type(k["__builtins__"]), c is k["__builtins__"], d is f.__builtins__)


for kind in dict, Plain, Missing, collections.OrderedDict, EndsMissing: given(kind)
names = Plain(vars(builtins))
show("built-in names", lambda: eval("sys._getframe().f_builtins is names, (lambda: sys._getframe())().f_builtins is names, (lambda: 0).__builtins__ is names",
                                    {"__builtins__": names, "names": names, "sys": sys}))


def inside(): return eval("there, len")
def inside2(): return eval("(lambda: (there, len))()")
def inside3(): return eval("globals()", None, {})
ns = Missing(eval=eval)
show("eval inside", types.FunctionType(inside.__code__, ns))
show("eval inside", types.FunctionType(inside2.__code__, ns))
show("eval inside", lambda: types.FunctionType(inside3.__code__, ns)() is ns)
del ns


# a function keeps the mapping, as an object, and itself in it
def make(source, kind=EndsMissing):
    k = kind()
    exec(source, k)
    return dict.__getitem__(k, "f")


gc.collect()
was = ended
f = make("def f(): return there")
print("kept", ended - was, f(), ended - was)
f.__globals__.clear()
print("no cycle", ended - was)
del f
print("ended", ended - was)
f = make("def f(): return there\ng = lambda: there")
show("kept", f)
gc.collect()
print("kept", ended - was)
del f
gc.collect()
print("ended", ended - was)
f = make("def f():\n def g():\n  yield there\n  yield len\n return g()", EndsGetitem)()
print("kept by a generator", next(f), ended - was, next(f))
del f
gc.collect()
print("ended", ended - was)
