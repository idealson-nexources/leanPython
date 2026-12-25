# Cycles through an exception of a local class and a container that C has seen, for each way that an exception has to hold something, and each container. The
# collection that ends them empties the cells first: what looks at a block of C then must not read them.
import contextvars, gc, os, subprocess, sys, types, weakref, raised
gc.disable()
def in_args(E, h): return E(h)
def in_cause(E, h): e = E(); e.__cause__ = c = E(h); return e
def in_context(E, h): e = E(); e.__context__ = E(h); return e
def in_traceback(E, h):
    try: raise E
    except E as e: return e
    finally: E = None
def in_notes(E, h): e = E(); e.__notes__ = [h]; return e
def in_attribute(E, h): e = E(); e.h = h; return e
def in_slot(E, h): e = E(); e.h = h; return e
in_slot.names = {"__slots__": ("h", "__weakref__")}
def in_group(E, h): return E("g", [ValueError(h)])
in_group.base = ExceptionGroup
def in_value(E, h): e = E(); e.value = h; return e
in_value.base = StopIteration
def in_file(E, h): e = E(1, "x"); e.filename = h; return e
in_file.base = OSError
def in_object(E, h): e = E("utf-8", b"x", 0, 1, "y"); e.object = b""; e.args = (h,); return e
in_object.base = UnicodeDecodeError

def cell():
    x = None
    def f(): return x
    def put(o): nonlocal x; x = o
    return f.__closure__[0], put
def a_list(): l = [[1]]; return l, lambda o: l.insert(0, o)
def a_dict(): d = {"a": [1], "b": 1 << 70}; return d, lambda o: d.__setitem__("x", o)
def big_dict(): d = {i: [i] for i in range(50)}; return d, lambda o: d.__setitem__(7, o)
def a_set(): s = {1, 1 << 70}; return s, s.add
def a_tuple(): l = [1]; return (l, "x"), l.append
class Plain: pass
def an_instance(): p = Plain(); p.a = [1]; return p, lambda o: setattr(p, "x", o)
def attributes(): p = Plain(); p.a = [1]; return p.__dict__, lambda o: setattr(p, "x", o)
def a_function():
    x = None
    def f(a=[1]): return x
    def put(o):
        nonlocal x
        x = o; f.__defaults__ = (o,); f.at = o
    return f, put
def a_module(): m = types.ModuleType("m"); m.a = [1]; return m, lambda o: setattr(m, "x", o)
def a_class():
    class C: a = [1]
    return C, lambda o: setattr(C, "x", o)
def a_context(): c = contextvars.Context(); return c, lambda o: c.run(var.set, o)
var = contextvars.ContextVar("var")

def shape(hold, holder, seen, before, ref, late):
    E = type("E", (getattr(hold, "base", Exception),), dict(getattr(hold, "names", {})))
    h, put = holder()
    if before: put(hold(E, h)); raised.lend(h)
    x = hold(E, h); put(x)
    if seen: raised.lend(h)
    # `Late` goes with them, and looks at the container then
    y = hold(E, [h, x, E] + [raised.Late(h)] * late); put(y)
    if seen: raised.lend(h)
    # not to the exceptions: a weak reference to an object keeps what it has of a built-in base, for now, and a cycle through that never ends
    return [weakref.ref(E, lambda r: calls.append(1))] if ref else []
def left(): return sum(c.__name__ == "E" for b in (Exception, ExceptionGroup, StopIteration, OSError, UnicodeDecodeError) for c in b.__subclasses__())
for late in 0, 1:
    for hold in in_args, in_cause, in_context, in_traceback, in_notes, in_attribute, in_slot, in_group, in_value, in_file, in_object:
        for holder in cell, a_list, a_dict, big_dict, a_set, a_tuple, an_instance, attributes, a_function, a_module, a_class, a_context:
            calls = []; alive = 0
            for ref in 0, 1:
                for seen in 0, 1:
                    for before in 0, 1:
                        refs = shape(hold, holder, seen, before, ref, late); gc.collect(); gc.collect(); alive += sum(r() is not None for r in refs)
            print(hold.__name__, holder.__name__, alive, len(calls), left(), *raised.numbers(), flush=True)
# What the C code of an object that goes finds in the container that has it, and that it has: empty, with nothing of what was there, but for a tuple.
# (what only a property or a staticmethod has is left out: CPython does not clear all of it)
def plain_function():
    def f(a=[1], *, b=[2]): pass
    return f, lambda o: setattr(f, "x", o)
def an_exception(): e = ValueError(1); return e, lambda o: setattr(e, "args", (o,))
def noted(): e = ValueError(1); e.add_note("n"); return e, e.__notes__.append
def an_iterator(): l = [1, 2]; i = iter(l); return i, l.append
def a_view(): d = {"a": 1}; return d.keys(), lambda o: d.__setitem__("x", o)
def a_proxy(): d = {"a": 1}; return types.MappingProxyType(d), lambda o: d.__setitem__("x", o)
def bytes_of():
    class B(bytearray): pass
    b = B(b"abc"); return b, lambda o: setattr(b, "x", o)
def a_generator():
    def f():
        l = []; yield l
        yield 1
    g = f(); l = next(g); return g, l.append
def a_method(): p = Plain(); p.a = [1]; return p.look, lambda o: setattr(p, "x", o)
Plain.look = lambda self: sorted(vars(self))
def of_list():
    class L(list): pass
    l = L([1]); return l, l.append
def of_dict():
    class D(dict): pass
    d = D(a=1); return d, lambda o: d.__setitem__("x", o)
def of_set():
    class S(set): pass
    s = S([1]); return s, s.add
def list_of_c(): l = raised.List([1]); return l, l.append
def dict_of_c(): d = raised.Dict(a=1); return d, lambda o: d.__setitem__("x", o)
for holder in (cell, a_list, a_dict, big_dict, a_set, a_tuple, an_instance, attributes, plain_function, a_module, a_class, an_exception, noted, an_iterator,
        a_view, a_proxy, bytes_of, a_generator, a_method, of_list, of_dict, of_set, list_of_c, dict_of_c):
    for seen in 0, 1:
        h, put = holder(); put(raised.Late(h, 1))
        if seen: raised.lend(h)
        del h, put; gc.collect(); gc.collect(); print(holder.__name__, seen, raised.said(), *raised.numbers(), flush=True)
# An instance that goes while its attributes stay, and the other way round.
for holder in of_list, of_dict:
    for keep in 0, 1:
        h, put = holder(); put(h); h.at = [1]; raised.lend(h); d = h.__dict__ if keep else h
        if not keep: h.me = raised.Late(h.__dict__, 1)
        del h, put
        if not keep: del d
        gc.collect(); gc.collect(); print(holder.__name__, keep, raised.said(), *raised.numbers(), d if keep else "", flush=True)
    d = None
# `__del__` finds all as it was, and a weak reference that was made before finds nothing any more when it is told.
class Told:
    def __init__(self, h, size): self.h = h; self.size = size
    def __del__(self): print("  __del__", self.size(self.h))
for holder, size in ((a_list, len), (a_dict, len), (big_dict, len), (a_set, len), (a_tuple, lambda t: (len(t), len(t[0]))), (cell, lambda c: type(c.cell_contents).__name__),
        (an_instance, lambda p: sorted(vars(p))), (attributes, sorted), (a_function, lambda f: (type(f()).__name__, f.__name__, len(f.__defaults__))), (a_module, lambda m: (m.a, m.__name__)),
        (a_class, lambda c: (c.a, c.__name__)), (of_list, len), (of_dict, len), (of_set, len), (list_of_c, len), (dict_of_c, len)):
    h, put = holder(); x = Told(h, size); put(x); raised.lend(h); print(holder.__name__)
    # (see above)
    w = None if holder in (of_list, of_dict, of_set) or type(h).__weakrefoffset__ == 0 else weakref.ref(h)
    r = weakref.ref(x, lambda r: print("  told", r() is None, w is None or w() is None))
    del h, put, x; gc.collect(); gc.collect(); print("  after", r() is None, w is None or w() is None, raised.said(), *raised.numbers(), flush=True)
# with each collection compared with a full search
if "again" not in sys.argv:
    r = subprocess.run([sys.executable, __file__, "again"], env={**os.environ, "LEANPYTHON_GCCHECK": "1"}, capture_output=True, text=True)
    print("again", r.returncode, r.stderr[-300:]); print(r.stdout)
