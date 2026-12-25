# What a class has under the name of a method, when it is an object of C: bound or called with the object in front (Py_TPFLAGS_METHOD_DESCRIPTOR).
import gc, sys
import methdescr as m


def show(f):
    try: r = f()
    except Exception as e: r = f"{type(e).__name__}: {e}"
    print(name(r), "bound", m.count())


def name(x):
    if isinstance(x, tuple): return "(" + ", ".join(map(name, x)) + ")"
    return f"<{type(x).__name__}>" if type(x).__module__ in ("methdescr", "__main__") else repr(x)


for T in m.Marked, m.Plain, m.Heap:
    print("==", T.__name__, bool(T.__flags__ >> 17 & 1))
    f = T("f")
    class P: g = f; __slots__ = "__dict__",
    class S: g = f; __slots__ = ()
    m.put(m.Bare, "g", f); m.put(m.Dicted, "g", f)
    class B(m.Bare): pass
    class D(m.Dicted): pass
    for C in P, S, m.Bare, m.Dicted, B, D:
        o = C(); print(C.__name__)
        show(lambda: o.g()); show(lambda: o.g(1, 2)); show(lambda: o.g(1, k=2)); show(lambda: o.g(*[3])); show(lambda: o.g(13)); print(name(C.g(o, 4)), m.count() * 0); show(lambda: (0, o.g)[1](5))
        show(lambda: o.g(o.missing)); show(lambda: o.nothing(print("not evaluated")))
        if hasattr(o, "__dict__"):
            o.g = lambda *a: ("of the instance", a); m.count(); show(lambda: o.g(6)); show(lambda: o.g(*[7])); del o.g; show(lambda: o.g(8))
            o.g = f; show(lambda: o.g(9)); o.__dict__.clear(); show(lambda: o.g(10))
        # the instance gets an attribute of that name while the arguments are evaluated: the method was found before
        if hasattr(o, "__dict__"): show(lambda: o.g(setattr(o, "g", 5))); show(lambda: o.g(1))
    # the end of an object that only the call holds
    class E(m.Bare):
        def __del__(self): print("end")
    show(lambda: E().g(print("arguments")))
    class A:
        g = f
        def __getattribute__(self, n): print("asked", n); return object.__getattribute__(self, n)
        def __getattr__(self, n): print("not found", n); raise AttributeError(n)
    show(lambda: A().g(1)); show(lambda: A().h(1))
    class M(type): g = f
    class X(metaclass=M): pass
    show(lambda: X.g(1)); show(lambda: super(P, P()).g(1))
    o = P(); before = sys.getrefcount(f), sys.getrefcount(o)
    for _ in range(1000): o.g(1)
    print(sys.getrefcount(f) - before[0], sys.getrefcount(o) - before[1], m.count())
    # a trace function
    seen = []; sys.setprofile(lambda fr, e, a: seen.append(e)); o.g(1); sys.setprofile(None); print(seen, m.count())

# the class of the function changes: the flag stays, so that a call does not ask the new `__get__`; reading the attribute does
def mine(self, o, c): return lambda *a: ("mine", a)
class P: g = m.Heap("f")
o = P(); show(lambda: o.g(1)); m.Heap.__get__ = mine
show(lambda: o.g(1)); show(lambda: (0, o.g)[1](1))
