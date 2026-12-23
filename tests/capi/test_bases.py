from bases import Plain, Full


def t(name, f):
    try: print(name, "->", f(), flush=True)
    except TypeError as e: print(name, "-> TypeError", e, flush=True)
class A(Plain, Full): pass
class B(Full, Plain): pass
class PyPlain(Plain): pass
class C(PyPlain, Full): pass
class News(Plain):
    def __new__(cls, *a): print("News.__new__"); return super().__new__(cls)
class D(News, Full): pass
class E(A): pass
class Py:
    def __new__(cls, *a): print("Py.__new__"); return super().__new__(cls)
class F(Py, Full): pass
class L(Plain, list): pass
class Di(Plain, dict): pass
class X(Plain, Exception): pass
class Slots(Plain, Py):
    __slots__ = "a", "b"
class Mixin: pass
class Err(Mixin, ValueError): pass
class Int(Mixin, int): pass
for c in A, B, C, D, E, F: t(c.__name__, lambda: c().get()); print(c.__base__.__name__)
for c in L, Di, X, Slots, Err, Int: t(c.__name__, lambda: type(c()).__name__); print(c.__base__.__name__)
for x in Plain, Full, object, list, int, BaseException:
    for c in A, B, C, E, F, L, Err, Int: t(f"{x.__name__}.__new__({c.__name__})", lambda: type(x.__new__(c)).__name__)
class M(type):
    def __call__(cls, *a): print("M.__call__"); return super().__call__(*a)
class Q(Plain, Full, metaclass=M): pass
t("Q", lambda: Q().get())
t("type.__call__", lambda: type.__call__(A).get())
