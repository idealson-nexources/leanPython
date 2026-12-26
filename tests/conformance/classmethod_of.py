# classmethod around what is not a function in Python
import functools
class A:
    def f(self, *a): return "f", type(self).__name__, len(a)
a = A()
class D:
    def __get__(self, o, t=None): return ("got", o, t)
class P:
    def __call__(self, *a): return len(a)
class B(dict):
    f = classmethod(len); g = classmethod(repr); h = classmethod(isinstance); d = classmethod(dict.fromkeys)
    m = classmethod(a.f); c = classmethod(int); D = classmethod(D()); P = classmethod(P()); p = classmethod(property(lambda c: c.__name__))
    fr = classmethod(dict.__dict__["fromkeys"]); w = classmethod(functools.partial(max, 3)); s = classmethod(staticmethod(len)); cc = classmethod(classmethod(lambda c: c)); w2 = classmethod([].__len__)
    u = classmethod(str.upper); v = classmethod(int.__add__); lam = classmethod(lambda c: c)
    n = classmethod(3)
import re
for o in B, B():
    for n in "f g h d m c D P p fr w s cc w2 lam u v n".split():
        try: x = getattr(o, n); print(n, type(x).__name__, re.sub("0x[0-9a-f]+", "", repr(x)), getattr(x, "__self__", None) is B)
        except Exception as e: print(n, type(e).__name__, e)
for f in (lambda: B.g(), lambda: B.h(type), lambda: B.m(), lambda: B.m(1), lambda: B.P(1), lambda: B.fr("ab"), lambda: B.s([1]), lambda: B.cc(), lambda: B.w2(), lambda: B.d("ab"), lambda: B.f(), lambda: B().g()):
    try: print(f())
    except Exception as e: print(type(e).__name__, e)
