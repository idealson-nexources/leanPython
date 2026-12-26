# subclasses of super: what their __init__ gives, and the text of a super object
class A:
    def f(self): return "A.f"
    f2 = f
class S(super):
    def __init__(self, a, b, more): super().__init__(a, b); self.more = more
class N(super):
    def __new__(cls, *a, **k): return super().__new__(cls)
class E(super):
    x = 1
    def f(self): return "own"
    def __getattr__(self, n): return "getattr " + n
class B(A):
    def f(self):
        s = S(B, self, 7); n = N(B, self)
        return s.f(), s.more, n.f(), type(n).__name__
    def g(self):
        s = E(A, self); s.__init__(A, self)
        try: s.gone()
        except TypeError as e: print(e)
        s.__init__(B, self); return s.f2(), str(s)
def t(f):
    try: print(f())
    except Exception as e: print(type(e).__name__, e)
b = B()
import gc, re, weakref
class Cycle(super):
    def __init__(self, o): self.me = self; super().__init__(B, o)
c = Cycle(b); w = weakref.ref(b); b2 = B(); w2 = weakref.ref(b2); d = Cycle(b2); print(c.f(), d.f(), c.__self__ is b, c.__thisclass__, c.__self_class__); del b2, d; gc.collect(); print(w() is b, w2())
for n in "f": t(getattr(b, n))
t(lambda: re.sub("0x[0-9a-f]+", "", str(b.g())))
for a in (), (1,), (1, 2), (A, 3), (A, b, 1), (B, A()), (A, None), (A,), (None, None): t(lambda: re.sub("0x[0-9a-f]+", "", repr(super(*a))))
t(lambda: super(A, b, x=1)); t(lambda: super(x=1)); t(lambda: S(B, b)); t(lambda: super.__new__(int)); t(lambda: super.__init__(1))
t(lambda: super(B).__get__(b, B).f()); t(lambda: type(S(B, None, 1).__get__(b, B))); t(lambda: type(S(B, b, 1).__get__(b, B)))
t(lambda: super(B, b).__init__(B))
t(lambda: E(B, b).f()); t(lambda: E(B, b).x); t(lambda: E(B, b).zork); t(lambda: vars(E(B, b)))
