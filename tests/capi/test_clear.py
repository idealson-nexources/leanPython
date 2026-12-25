# A collection ends classes together with their instances, which stand in cells, lists, dicts, sets and contexts that C has: what is looked at before C code
# runs is whole.
import contextvars, gc, weakref, clear
gc.disable()
def one():
    class A(clear.Box): pass
    return A, A
def under():
    class A(clear.Box): pass
    class B(A): pass
    return B, A
def over():
    class A(clear.Box): pass
    class B(A): pass
    return A, B
def with_meta():
    class M(type): pass
    class A(clear.Box, metaclass=M): pass
    return A, M
def mixed():
    class P: pass
    class A(P, clear.Box): pass
    return A, P
def of_mixed():
    class P: pass
    class A(P, clear.Box): pass
    class B(A): __slots__ = ()
    return B, A
def error():
    # not through `args`: such a cycle never ends here, which is another matter
    class E(Exception):
        def __new__(cls, *a): e = super().__new__(cls); e.a = a; return e
        def __init__(self, *a): pass
    return E, E
def python():
    class A:
        def __init__(self, *a): self.a = a
    class B(A): pass
    return B, A
def of_c(): return clear.Box, None
def cell():
    x = None
    def f(): return x
    def put(o): nonlocal x; x = o
    return f.__closure__[0], put
def a_list(): l = [1]; return l, lambda o: l.insert(0, o)
def a_dict(): d = {"a": [1], "b": 1 << 70}; return d, lambda o: d.__setitem__("x", o)
def a_set(): s = {1, 1 << 70}; return s, lambda o: s.add(1 << 80 if type(o) is list else o)
class Plain: pass
def attributes(): p = Plain(); p.a = [1]; p.b = 1 << 70; return p.__dict__, lambda o: setattr(p, "x", o)
var = contextvars.ContextVar("var")
def context(): c = contextvars.Context(); return c, lambda o: c.run(var.set, o)
def shape(classes, holder, change, seen, before):
    C, D = classes(); h, put = holder(); more = [(), (h,), (lambda: put([3]),)][change]
    if before: put(C(h)); clear.lend(h)
    x = C(h, *more); put(x)
    if seen: clear.lend(h)
    y = C([h, x, D], *more); put(y)
    if seen: clear.lend(h)
    # without `clear.Box`, which stays and whose instances have no weak references
    return [weakref.ref(o, lambda r: calls.append(1)) for o in ((C, D, x, y) if D else ())]
def collect():
    gc.collect()
    # the look for `__del__` in the class of an instance keeps it until the next collection
    if classes in (error, python): gc.collect()
for classes in one, under, over, with_meta, mixed, of_mixed, error, python, of_c:
    for holder in cell, a_list, a_dict, a_set, attributes, context:
        left = 0; calls = []; refs = []
        for change in 0, 1, 2:
            for seen in 0, 1:
                for before in 0, 1:
                    refs += shape(classes, holder, change, seen, before); collect(); left += sum(r() is not None for r in refs); refs.clear()
        # many at once
        for i in range(30): refs += shape(classes, holder, 1, 1, 0)
        collect(); print(classes.__name__, holder.__name__, left + sum(r() is not None for r in refs), len(calls), clear.numbers()[1], flush=True)
