import slots
class Plain: __slots__ = ("a", "b")
class M(slots.Meta): pass
class C(metaclass=slots.Meta): __slots__ = ("a", "b")
class D(C): __slots__ = ("c",)
class E(D): __slots__ = ()
class F(metaclass=M): __slots__ = ("a",)
G = slots.Meta("G", (), {"__slots__": ("x", "y", "z")})
for c in (Plain, C, D, E, F, G): print(c.__name__, "size, metaclass's basicsize and itemsize, basicsize, members:", slots.members(c))
