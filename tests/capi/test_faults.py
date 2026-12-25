import gc, resource, sys
from faults import *

def say(f, *a):
    try: print(f(*a))
    except BaseException as e:
        c = e.__cause__
        print(type(e).__name__, e, *([type(c).__name__, c] if c else []))
    return f

# an allocation that fails
say(NoRoom)
class R(NoRoom): pass
print(type(R()).__name__)
for T in Bare, List, Error:
    class B(T):
        def __init__(self): print("not here")
    alloc_fails(B); say(B); say(T.__new__, B)

# an attribute whose descriptor says that there is none
class D:
    @property
    def none(self): raise AttributeError("none here")
    @property
    def bad(self): raise ValueError("bad")
    @property
    def good(self): return "good"
    x = 1
o = D(); o.y = 2
for n in "none", "bad", "good", "x", "y", "z": say(quiet, o, n)
say(quiet, o, "none", {"none": 3}); say(quiet, o, "x", {"x": 3}); say(quiet, o, 5)

# types that are not made, and what they took
class X: pass
say(make, 0, (object, X)); say(make, 1, X); print(X.__subclasses__())
T = make(0, X); print(T.__module__, T.__qualname__, T.__doc__, [c.__name__ for c in X.__subclasses__()])
def many(n):
    for i in range(n):
        for a in (0, (object, X)), (1, X):
            try: make(*a)
            except (TypeError, SystemError): pass
def room(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // (1024 if sys.platform != "darwin" else 1 << 20)
many(1000); gc.collect(); n = room(); many(5000); gc.collect(); print("more memory" if room() - n > 8 else "no more memory", len(X.__subclasses__()))
