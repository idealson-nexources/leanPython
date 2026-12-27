# What a class statement, an assignment of `__bases__` or `__class__` and `object.__new__` refuse, in which order they look, and what a refusal leaves behind.
import copyreg, typing
def t(f):
    try: v = f()
    except Exception as e: print(f.__name__, type(e).__name__, e)
    else: print(f.__name__, v)
class M(type):
    def mro(c): return super().mro()
class Own(type):
    def mro(c): return [c, object]
class A: pass
class S: __slots__ = "x"
@t
def mro_and_slots():
    class C(metaclass=M): __slots__ = ("a", "b")
    class D(C): __slots__ = ("c",)
    c = D(); c.a = 1; c.c = 2
    return D.__mro__[1:], c.a, c.c, hasattr(c, "__dict__")
@t
def mro_own_and_slots():
    class C(S, metaclass=Own): __slots__ = ("a",)
    return C.__mro__[1:], C.__base__, C.__basicsize__
@t
def slot_name_first():
    class C(A, A): __slots__ = ("1a", "b"); b = 1
@t
def slot_not_text():
    class C(A, A): __slots__ = (1,)
@t
def slot_conflict_after():
    class C: __slots__ = ("b", "__dict__", "__dict__"); b = 1
@t
def slot_conflict():
    class C(A, A): __slots__ = ("b",); b = 1
@t
def slot_dict_twice():
    class C(A): __slots__ = ("__dict__",)
@t
def slot_weakref_twice():
    class C(A): __slots__ = ("__weakref__",)
@t
def twice():
    class C(A, A): pass
@t
def twice_own_mro():
    class C(A, A, metaclass=Own): pass
    return C.__mro__[1:], C.__bases__
@t
def hash_none():
    class C:
        def __eq__(s, o): return 1
    return list(vars(C))
for new, old in (list, dict), (A, S), (S, A), (type, A), (A, type), (Exception, A), (A, Exception), (object, list), (object, A), (typing.Generic, A), (set, frozenset), (int, A):
    class Base(old): pass
    def bases():
        class C(old): pass
        C.__bases__ = (new,); return C.__bases__
    t(bases)
class S2: __slots__ = "x"
class S3: __slots__ = "y"
class L(list): pass
class B(A): pass
class W: __slots__ = "__weakref__"
class N: __slots__ = ()
for old in A, S, L, N:
    for new in A, S, S2, S3, L, B, W, N, int, object, list:
        def cls():
            o = old(); o.__class__ = new; return type(o).__name__
        t(cls)
for c in A, S, L:
    for k in object, list, int, Exception, dict, BaseException:
        def new(): return type(k.__new__(c)).__name__
        t(new)
@t
def slotnames():
    class C(S): __slots__ = "y"
    o = C(); o.x = 1; o.y = 2
    r = o.__reduce_ex__(2); return r[2], C.__dict__["__slotnames__"]
class Set:
    def __set__(s, o, v): print("set", end=" ")
class Del:
    def __delete__(s, o): print("delete", end=" ")
class Desc(type): a = Set(); b = Del()
class C(metaclass=Desc): pass
@t
def no_delete(): del C.a
@t
def no_set(): C.b = 1
C.a = 1; del C.b; print()
class C0:
    def __setattr__(s, n, v): print("set", n, end=" ")
    def __getattribute__(s, n): print("get", n, end=" "); return 1
class C1(C0): pass
class C2: pass
class C3(C2, C1, C0): pass
@t
def refused_bases():
    # a subclass has no order any more: everything stays as it was
    C1.__bases__ = (C2,)
o = C1(); o.x = 1; o.y; print(C1.__bases__, C1.__mro__, C2.__subclasses__())
o = C3(); o.x = 1; o.y; print()
