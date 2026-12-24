# The same keys given to built-in functions, kept no longer than the call, and errors of **.
import sys, types, weakref, gc, itertools, _thread, threading, pickle, operator, builtins, functools
class K(str):
    def __hash__(self): return 12345
def T(f):
    try: return f()
    except Exception as e: return type(e).__name__ + ": " + str(e)
def f(**k): return [(type(n).__name__, str.__str__(n), v) for n, v in k.items()]
# built-in functions do not leave one of the two aside
for q in [lambda: pow(2, 3, foo=1), lambda: sum([1], foo=1), lambda: round(1.5, foo=1), lambda: __import__("sys", foo=1), lambda: types.ModuleType("m", foo=1), lambda: print(foo=1),
          lambda: pow(2, 3, **{"mod": 5, K("mod"): 7}), lambda: max([1], **{"key": None, K("key"): 3}), lambda: sorted([1], **{"key": None, K("key"): 3}),
          lambda: list(zip([1], **{"strict": True, K("strict"): False})), lambda: "a b".split(**{"sep": " ", K("sep"): "b"}), lambda: round(1.234, **{"ndigits": 1, K("ndigits"): 2}),
          lambda: "x".encode(**{"encoding": "ascii", K("encoding"): "utf-8"}), lambda: ImportError("x", **{"name": "a", K("name"): "b"}),
          lambda: f.__code__.replace(**{"co_name": "a", K("co_name"): "b"}).co_name, lambda: enumerate([], **{"start": 1, K("start"): 2}),
          lambda: list(itertools.zip_longest([1], [1, 2], **{"fillvalue": 1, K("fillvalue"): 2})), lambda: open("/dev/null", **{"mode": "r", K("mode"): "w"}),
          lambda: property(**{"doc": "a", K("doc"): "b"}).__doc__]:
    r = T(q); print("TypeError" if isinstance(r, str) and r.startswith("TypeError") else ("?", r))
# the key ends with the call
class W(K): pass
def dead():
    k = W("a"); r = weakref.ref(k); d = {"a": 1, k: 2}; print(f(**d)); del d, k; return r() is None
print(dead())
def dead2():
    k = W("a"); r = weakref.ref(k)
    try: (lambda **k: 1 // 0)(**{"a": 1, k: 2})
    except ZeroDivisionError: pass
    del k; return r() is None
print(dead2())
# nested, kept, many
def deep(n, **k): return deep(n - 1, **{K("n%d" % n): n, **k}) if n else sorted((str.__str__(a), b) for a, b in k.items())
print(deep(5))
p = functools.partial(f, **{K("x"): 1}); print(p(), p(x=2), p(**{K("x"): 3}), p.keywords == {K("x"): 1})
r = []; e = threading.Event()
_thread.start_new_thread(lambda *a, **k: (r.append(f(**k)), e.set()), (), {"a": 1, K("a"): 2}); e.wait(); print(r)
for i in range(3000): f(**{W(str(i % 7)): i})
print(sum(isinstance(o, W) for o in gc.get_objects()))
def g():
    x = yield
    yield f(**{"a": 1, K("a"): x})
i = g(); next(i); print(i.send(5))
class Bad(str):
    def __hash__(self): raise ValueError("no hash")
class NH(str): __hash__ = None
d = {}
print(T(lambda: f(**{Bad("a"): 1})), T(lambda: f(**{NH("a"): 1})))
class Mp:
    def __init__(s, *k): s.k = k
    def keys(s): return s.k
    def __getitem__(s, k): return type(k).__name__
print(T(lambda: f(**Mp("a", "a"))), T(lambda: f(**Mp("a", K("a")))), T(lambda: f(**Mp(Bad("a")))), T(lambda: f(**Mp("a", 1))), T(lambda: f(**Mp(1, 1))), T(lambda: f(a=1, **Mp("a"))), T(lambda: f(**{"b": 1}, **Mp(K("b"), "b"))))
print(T(lambda: f(**{K("a"): 1}, **{K("a"): 2})), T(lambda: f(**{K("b"): 1}, a=2, **{"c": 3, K("a"): 4})), T(lambda: f(**{K("b"): 1, 2: 3})))
class N(int): pass
print(T(lambda: f(**{1: 2}, **{N(1): 3})), T(lambda: f(**{1: 2}, **{2: 3})))
