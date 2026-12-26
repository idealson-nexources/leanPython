# `object.__new__` after a `__new__` written in Python was deleted or replaced
def t(f):
    try: print(f())
    except Exception as e: print(type(e).__name__, e)
class A:
    def __new__(cls, *a): return object.__new__(cls)
class B(A): pass
class I(A):
    def __init__(self, x): self.x = x
print(type(B(1)))
del A.__new__
t(lambda: type(B(1))); t(lambda: type(B())); t(lambda: type(A(1))); t(lambda: I(1).x); t(lambda: object.__new__(B, 1)); t(lambda: object.__new__(I, 1).__class__)
class C:
    def __init__(self, *a): pass
class D(C): pass
D(1); del C.__init__
t(lambda: D(1)); t(lambda: type(D())); t(lambda: D().__init__(1)); t(lambda: C(1))
class E: pass
t(lambda: E(1)); t(lambda: E().__init__(1)); t(lambda: object(1)); t(lambda: object.__new__(E, 1)); t(lambda: object().__init__(1))
E.__new__ = lambda c, *a: object.__new__(c); t(lambda: type(E(1))); t(lambda: type(E().__init__(1)))
del E.__new__; t(lambda: E(1)); t(lambda: type(E()))
E.__init__ = lambda s, *a: None; t(lambda: type(E(1))); del E.__init__; t(lambda: E(1))
class F:
    __new__ = object.__new__
t(lambda: F(1)); del F.__new__; t(lambda: F(1))
class G(int):
    def __new__(c, *a): return int.__new__(c, 5)
class H(G): pass
print(H(1, 2)); del G.__new__; t(lambda: H(1, 2)); t(lambda: H("7"))
class J(list):
    def __new__(c, *a): return list.__new__(c)
class K(J): pass
del J.__new__; t(lambda: K([1])); t(lambda: K(1, 2))
