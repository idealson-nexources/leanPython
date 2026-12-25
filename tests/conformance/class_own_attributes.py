# `object.__getattribute__` on a class: the class is an instance like another, its bases are not looked at
class M(type):
    m = 5
    @property
    def p(self): return "p"
class A(metaclass=M): x = 1; f = lambda s: 1
class B(A): y = 2; g = property(lambda s: 3); s = staticmethod(len)
def t(*a):
    try: r = object.__getattribute__(*a)
    except Exception as e: r = f"{type(e).__name__}: {e}"
    print(a[1], type(r).__name__ if " at 0x" in repr(r) else r)
for n in "x y m p g s __name__ __mro__ nope __doc__ __init__ __class__".split(): t(B, n)
t(int, "nope"); t(len, "nope"); t(B(), "x")
try: object.__setattr__(B, "z", 1)
except Exception as e: print(type(e).__name__, e)
