# What a special method sees of the operation that calls it: the count of references of its object, by which pandas tells `self.df["a"] += 1` from the
# change of a temporary object, and the instruction where the caller is, that pandas reads too. (The counts of simple operations: special_methods_refs.)
import dis, sys
from sys import getrefcount as rc
out = []
def note(x): out.append(rc(x))
def where(depth=2):
    f = sys._getframe(depth)
    op = dis.opname[f.f_code.co_code[f.f_lasti]]
    # the entries after a call: CPython is there when it runs a Python function without calling itself
    out.append("CALL" if op == "CACHE" else op)
class C:
    def __init__(self, seen=note): self.__dict__["seen"] = seen
    def m(self, *a, **k): note(self)
    def p(self, a=1, *, b=2): note(self)
    def __getitem__(self, k): note(self); return 5
    def __setitem__(self, k, v): note(self)
    def __getattr__(self, n): note(self); return 5
    def __setattr__(self, n, v): note(self)
    def __instancecheck__(self, x): note(self); return True
    def __subclasscheck__(self, x): note(self); return True
    def __aiter__(self): note(self); return self
    async def __anext__(self): raise StopAsyncIteration
    def __await__(self): note(self); return iter(())
    async def __aenter__(self): note(self)
    async def __aexit__(self, *a): pass
class Holder:
    def __init__(self, v): self.v = v
none, one, k1 = {}, (1,), {"b": 1}
def asynchronous(x, how):
    async def w():
        if how == "with":
            async with x: note(x)
        elif how == "for":
            async for y in x: pass
        else: await x
    try: w().send(None)
    except StopIteration: pass
print("references")
for text in '''X.m()|X.m(**none)|X.m(**{})|X.m(**k1)|X.m(1, **k1)|X.m(*one, **k1)|X.m(a=1, **k1)|X.p(**k1)|X.p(3, **k1)|getattr(X, "m")(**k1)|b = X.m; b(**k1)|C.m(X, **k1)
X["k"] = 1|X["k"] += 1|X[1:2] += 1|X.y = 1|X.y += 1|X["k"]|X.y|isinstance(1, X)|isinstance(1, (X,))|issubclass(int, X)|asynchronous(X, "for")|asynchronous(X, "await")
asynchronous(X, "with")'''.replace("\n", "|").split("|"):
    row = []
    for before, form in ("v = C()", "v"), ("a = Holder(C())", "a.v"), ("l = [C()]", "l[0]"), ("global g; g = C()", "g"), ("v = C()\n def h(): return v", "v"), ("pass", "C()"), ("pass", "Holder(C()).v"):
        ns = dict(globals()); exec(f"def f():\n {before}\n {text.replace('X', form)}", ns)
        out.clear(); ns["f"]()
        row.append(" ".join(map(str, out)))
    print(f"{text:28}", " | ".join(row))
# an object that is called itself, held by an attribute of a temporary one
class D:
    def __call__(self, *a): note(self)
out.clear(); Holder(D()).v(); Holder(D()).v(1); Holder(Holder(D())).v.v(); print("called", out)

print("instructions")
class W:
    def __getattr__(self, n): where(); return self
    def __getitem__(self, k): where(); return self
    __setitem__ = __delitem__ = __call__ = m = __add__ = __radd__ = __iadd__ = __eq__ = __lt__ = lambda self, *a, **k: where() or self
    __setattr__ = __delattr__ = lambda self, *a: where()
    def __bool__(self): where(); return True
    def __iter__(self): where(); return iter((1, 2))
    def __contains__(self, k): where(); return True
    def __enter__(self): where(); return self
    def __exit__(self, *a): pass
    def __neg__(self): where(); return self
    def __format__(self, f): where(); return ""
    def __hash__(self): where(); return 1
def func(*a, **k): where()
for text in '''X[0]|X[0] = 1|X[0] += 1|X[0][1] += 1|X[1:2]|X[1:2] = 1|X[1:2] += 1|del X[0]|X.y|X.y = 1|X.y += 1|X.y.z += 1|del X.y|X()|X(1)|X[0](1)|X.m()|X.m(1, 2)|X.m(a=1)|X.m(*one)|X.m(**k1)|X.m(1, *one, a=1, **k1)
func()|func(1)|func(a=1)|func(*one, **none)|func(X[0], X.y)|X + 1|1 + X|X += 1|X == 1|1 in X|not X|X and 1|X or 1|1 if X else 2|-X|f"{X}"|f"{X:>3}"|{X}|{X: 1}|[*X]|(*X, 1)|if X: pass|if not X: pass|if X and X: pass|for y in X: pass
with X: pass|a, b = X|a, *b = X|assert X|a = X[0] = X.y = 1|X[X[0]] = X.y|func(func(1), *one)'''.replace("\n", "|").split("|"):
    ns = dict(globals()); exec(f"def f(X):\n {text}", ns)
    out.clear(); ns["f"](W())
    print(f"{text:30}", *out)

print("places")
import traceback
n = 5
def unpack(): return [
    1, *n]
for f in (lambda: [1, *n], lambda: (1, *n), lambda: {1, *n}, lambda: print(1, *n), lambda: print(*n), lambda: print(*n, 1), lambda: print(1, *n, end=""), lambda: [1, *(2,), *n, 3],
          lambda: {**n}, lambda: print(**n), lambda: n[1, *n], lambda: [1, *[2, *n]], unpack):
    try: f()
    except TypeError as e: print(f"{e}: line {e.__traceback__.tb_next.tb_lineno - f.__code__.co_firstlineno}, {traceback.format_tb(e.__traceback__.tb_next)[0].split(chr(10), 2)[2].count('^')} marks")

print("ends")
class End:
    def __init__(self, v): self.v = v
    def __del__(self): print(" end", end="")
def say(n): print(" argument", end=""); return n
def called(*a, **k): print(" call", *a, end="")
def ends():
    End(called).v(); print(" .", end="")
    End(called).v(say(1)); print(" .", end="")
    End(called).v(say(1), *[2]); print(" .", end="")
    End(called).v(say(1), a=2); print(" .", end="")
    End(End(called)).v.v(say(1)); print(" .", end="")
    v = End(called); v.v(say(1)); print(" .", end="")
    v = None; print()
ends()

print("one call of __index__")
class I:
    def __init__(self, n=0): self.n = n
    def __index__(self): print(" index", end=""); return self.n
def attempt(f):
    try: r = f()
    except Exception as e: r = f"{type(e).__name__}: {e}"
    print(" ", r)
v, w = memoryview(bytearray(b"abcd")), memoryview(bytearray(b"abcd")).cast("B", [2, 2])
def store(v, k, x): v[k] = x; return v.tolist()
def delete(v, k): del v[k]
for f in (lambda: v[I()], lambda: store(v, I(1), 7), lambda: store(v, I(1), I(8)), lambda: w[I(1), I()], lambda: store(w, (I(), I(1)), 7), lambda: v[I(9)], lambda: v[2 ** 100], lambda: v[I(-2 ** 100)], lambda: w[0, 2 ** 99],
          lambda: v["a"], lambda: w[I()], lambda: w[I(), "a"], lambda: w[I()], lambda: w[0, 0, I()]): attempt(f)

print("a method of two is missing")
class S:
    def __setitem__(self, k, v): pass
class R:
    def __delitem__(self, k): pass
class L(list): __setitem__ = S.__setitem__
class T(tuple): __setitem__ = S.__setitem__
class N: pass
for x in S(), R(), L([1]), T([1]), N(), object(), 1, None, (1,), "a", b"a", range(3), frozenset(), {}.keys(), len, int, (y for y in "a"), 1.5:
    print(type(x).__name__)
    for k in 0, "a", slice(1): attempt(lambda: delete(x, k)); attempt(lambda: x.__class__ in (S, L, T) or store(x, k, 1))

print("the start of a code, also where the first instructions have its place")
def start(f, e, a): print(" ", e, f.f_code.co_name, f.f_lineno - f.f_code.co_firstlineno, dis.opname[f.f_code.co_code[f.f_lasti]])
def starts(v=1):
    class Plain: a = 1
    class Free: a = v
    g = (v for _ in "a")
    return [v for _ in "a"], (lambda: v)(), next(g), g
sys.settrace(start); kept = starts(); sys.settrace(None)
