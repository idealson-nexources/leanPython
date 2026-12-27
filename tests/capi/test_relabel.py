# `__class__` of instances of types written in C, and `__bases__` of classes derived from them.
import relabel
from relabel import *


class P(A): pass
class Q(Same): pass
class E(A): __slots__ = ()
class E2(Same2): __slots__ = ()
class S(A): __slots__ = "x",


kinds = [A, Other, Same, Same2, Larger, Own, P, Q, E, E2, S]
for a in kinds:
    for b in kinds:
        if a is b: continue
        x = a()
        try:
            x.__class__ = b
            print(a.__name__, "->", b.__name__, type(x).__name__, x.value)
        except TypeError as e:
            print(a.__name__, "->", b.__name__, e)
        del x

for c in P, Q, E, E2, S:
    for b in kinds:
        if b in (c, P, Q, E, E2, S): continue
        old = c.__bases__
        try:
            c.__bases__ = b,
            print(c.__name__, "from", b.__name__, c().value if b is not Other else "")
            c.__bases__ = old
        except TypeError as e:
            print(c.__name__, "from", b.__name__, e)

class Add:
    def __add__(self, other): return "added"
class Num(Add): pass
class Root: pass
class Plain(Root): pass
class Below(Plain): pass
for c in Below, Plain: print(seen(c))
Plain.__bases__ = Num,
for c in Below, Plain: print(seen(c), c() + 1)
Plain.__bases__ = Add,
for c in Below, Plain: print(seen(c), c() + 1)
class Late(P): pass
print(seen(Late))
P.__bases__ = Same,
print(seen(Late), Late().value, isinstance(Late(), Same))

Ends.base = A
x = Ends()
del x
Ends.base = Larger
x = Ends()
import sys, io
sys.stderr = io.StringIO()
del x
print(sys.stderr.getvalue().splitlines()[-1])
