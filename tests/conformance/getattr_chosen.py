# which __getattr__ answers when the class changes while an attribute is looked for
def new(first=None, own=False):
    class B: pass
    class C(B):
        @property
        def x(self): act(C, B); raise AttributeError("no x")
    if first: (B if own else C).__getattr__ = first
    return C, B
one = lambda s, n: "one " + n
two = lambda s, n: "two " + n
def add(C, B): C.__getattr__ = two
def addb(C, B): B.__getattr__ = two
def drop(C, B):
    for k in C, B:
        if "__getattr__" in vars(k): del k.__getattr__
def whole(C, B): C.__getattribute__ = lambda s, n: "whole " + n
def show(title, f):
    try: print(title, f())
    except AttributeError as e: print(title, "AttributeError", e)
for act in add, addb, drop, whole:
    for first, own in (None, False), (one, False), (one, True):
        n = act.__name__ + (" first" if first else "") + (" base" if own else "")
        C, B = new(first, own); o = C(); show(n + " x", lambda: o.x); show(n + " again", lambda: o.x)
        C, B = new(first, own); o = C(); show(n + " getattr", lambda: getattr(o, "x", "default")); 
        C, B = new(first, own); o = C(); show(n + " hasattr", lambda: hasattr(o, "x"))
        C, B = new(first, own); o = C(); show(n + " call", lambda: o.x())if act is None else None
        def ga(s, n): act(C, B); return object.__getattribute__(s, n)
        C, B = new(first, own); C.__getattribute__ = ga; o = C(); show(n + " own", lambda: o.zz)
# through the bases, and taken away
class P: pass
class Q: __getattr__ = one
class R(P): pass
r = R(); show("before", lambda: r.a); R.__bases__ = (Q,); show("bases", lambda: r.a); R.__bases__ = (P,); show("back", lambda: r.a)
Q.b = 1; s = Q(); del Q.__getattr__; show("deleted", lambda: s.a); setattr(Q, "__getattr__", two); show("set", lambda: s.a)
class Slot: __slots__ = "x", "__dict__"
t = Slot(); show("slot", lambda: t.x); Slot.__getattr__ = one; show("slot", lambda: t.x); show("other", lambda: t.y)
class Meta(type): pass
class K(metaclass=Meta): pass
show("class", lambda: K.z); Meta.__getattr__ = two; show("class", lambda: K.z)
