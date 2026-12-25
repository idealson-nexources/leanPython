# What `sys.getrefcount` answers for the object whose special method an operation runs: the variables and containers that refer to it, the stack of
# the caller, the frame of the method, and the argument of `getrefcount`. pandas tells by it whether `x[...] = y` changes a temporary object.
# Each operation runs once: CPython has one reference less in `x[k]` and in `str(x)` after it specialized them.
import math, operator, sys, warnings
from sys import getrefcount as rc
out = []
def note(x): out.append(rc(x))
class B:
    def __setitem__(self, k, v): note(self)
    def __getitem__(self, k): note(self); return k
    def __delitem__(self, k): note(self)
    def __contains__(self, k): note(self); return True
    def __call__(self, *a, **k): note(self)
    def __len__(self): note(self); return 1
    def __iter__(self): note(self); return iter(())
    def __next__(self): note(self); raise StopIteration
    def __reversed__(self): note(self); return []
    def __eq__(self, o): note(self); return True
    def __lt__(self, o): note(self); return True
    def __hash__(self): note(self); return 1
    def __repr__(self): note(self); return "r"
    def __str__(self): note(self); return "s"
    def __format__(self, f): note(self); return "f"
    def __bytes__(self): note(self); return b"f"
    def __bool__(self): note(self); return True
    def __index__(self): note(self); return 0
    def __int__(self): note(self); return 0
    def __float__(self): note(self); return 0.0
    def __complex__(self): note(self); return 0j
    def __add__(self, o): note(self)
    def __radd__(self, o): note(self)
    def __iadd__(self, o): note(self); return self
    def __pow__(self, o, m=None): note(self)
    def __matmul__(self, o): note(self)
    def __neg__(self): note(self)
    def __abs__(self): note(self)
    def __round__(self, n=None): note(self)
    def __divmod__(self, o): note(self)
    def __enter__(self): note(self)
    def __exit__(self, *a): note(self)
    def __getattr__(self, n): note(self); return 1
    def __setattr__(self, n, v): note(self)
    def __delattr__(self, n): note(self)
    def __dir__(self): note(self); return []
    @property
    def p(self): note(self)
    @p.setter
    def p(self, v): note(self)
    @p.deleter
    def p(self): note(self)
    def m(self, *a): note(self)
class D:
    def __get__(self, o, t): note(self); note(o)
    def __set__(self, o, v): note(self); note(o); note(v)
    def __delete__(self, o): note(self); note(o)
class H: d = D()
class Del(B):
    def __del__(self): pass
operations = '''X["k"] = 1|X["k"]|X[1:2]|X[1:2] = 1|del X["k"]|0 in X|0 not in X|X()|X(1)|X(k=1)|X(*(1, 2))|len(X)|iter(X)
for _ in X: pass|[*X]|next(X)|reversed(X)|X == 1|1 == X|X != 1|X < 1|1 > X|hash(X)|{X}|{X: 1}|{}.get(X)|repr(X)|f"{X}"|f"{X!r}"|f"{X:>3}"
format(X)|bytes(X)|bool(X)|not X|[1][X]|int(X)|float(X)|X + 1|1 + X|z = X; z += 1|X ** 2|X @ 1|-X|abs(X)|round(X)|divmod(X, 1)
if X: pass|X and 1|X or 1|1 if X else 2|while X: break|assert X|if X == 1: pass|1 in [X]|(X,) == (1,)
with X: pass|X.nope|getattr(X, "nope", 1)|hasattr(X, "nope")|X.y = 1|setattr(X, "y", 1)|del X.y|X.p|X.p = 1|del X.p|X.m()|X.m(1)|operator.index(X)|operator.add(X, 1)'''
def run(name, make, names, text):
    row = []
    for form in names:
        src = text.replace("X", form)
        ns = {"make": make, "operator": operator}
        exec("def f(a, l, d, h):\n v = l[0]; l[0] = None\n if %r != 'v': a.x = l2 = [v]; d['k'] = v; globals()['g'] = v; l = l2; del v, l2\n else: pass\n T = make\n %s" % (form, src.replace("\n", "\n ")), ns)
        class A: pass
        out.clear()
        try: ns["f"](A(), [make()], {}, None)
        except StopIteration: out.append("stop")
        row.append(" ".join(map(str, out)))
    print(f"{name}{text:26}", " | ".join(row))
for text in operations.replace("\n", "|").split("|"):
    run("", B, ["v", "a.x[0]", "g", 'd["k"]', "make()", "[make()][0]"], text)
for text in "X.d|X.d = [1]|del X.d|getattr(X, 'd')".split("|"):
    run("H: ", H, ["v", "g", "make()"], text)
for text in 'X["k"] = 1|X["k"]|X()|len(X)|X.m()'.split("|"):
    run("Del: ", Del, ["v", "g", "make()"], text)
# what `str` and `bytes` take from a special method may be of a subclass, whose `__init__` then runs with their arguments
def sub(base):
    class S(base):
        def __init__(self, *a): print("init of a", base.__name__, len(a))
    return S
s, b, i, f, c = sub(str)("a"), sub(bytes)(b"a"), sub(int)(3), sub(float)(1.5), sub(complex)(1j)
class Gives:
    def __str__(self): return s
    def __bytes__(self): return b
    def __int__(self): return i
    def __float__(self): return f
    def __complex__(self): return c
    def __reversed__(self): return s
warnings.simplefilter("ignore")
for t in str, bytes, int, float, complex, bool, reversed: print(t.__name__, type(t(Gives())).__name__)
