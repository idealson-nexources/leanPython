"""A function that refers to itself (through its closure), given to a function written in C, must be freed by gc.collect(), with what it holds.
libsass gets such a function for each stylesheet that Odoo compiles. Needs libsass and MarkupSafe. Ends with 1 if something is still there."""
import gc, sys, weakref
import sass, markupsafe._speedups as speedups

class A: pass

def simple(a):
    def f(*args): a
    return f

def itself(a):
    def f(*args): a; f
    return f

def by_another(a):
    def g(): f
    def f(*args): a; g
    return f

class Instance:
    def __init__(self, a): self.a = a; self.me = self
    def __call__(self, *args): pass

def compile(f): sass.compile(string="a{b:c}", importers=[(0, f)])  # gives C a function of its own, which refers to itself and to `f`

print(sys.version.split()[0]); bad = 0
for make in (simple, itself, by_another, Instance):
    for give in (lambda f: None, len, compile, speedups.escape):
        held, functions, err = [], [], ""
        for _ in range(20):
            a = A(); f = make(a); held.append(weakref.ref(a)); functions.append(weakref.ref(f))
            try: give(f)
            except Exception as e: err = type(e).__name__
            del a, f
        for _ in range(3): gc.collect()
        n = [sum(r() is not None for r in l) for l in (held, functions)]; bad += any(n)
        print(f"{make.__name__:11} given to {getattr(give, '__module__', None) or ''}.{give.__name__:14} still there, of 20: captured {n[0]:2}, function {n[1]:2} {err}")
sys.exit(bad > 0)
