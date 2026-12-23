import gc
import sys
import weakref
from address import *


class A: pass
class S: __slots__ = ("x", "__weakref__")
class D(dict): pass
class L(list): pass
class E(Exception): pass
class B(A):
    def __repr__(self): return "B!"
    def f(self): pass
def f(): pass
def g(): yield 1


made = [A(), S(), D(a=1), L([1]), E(1), B(), f, g(), [1], {"a": 1}, {1}, frozenset([1, 2]), bytearray(b"a"), memoryview(b"ab"), sys, iter([1]), len,
        property(f), staticmethod(f), A, lambda: 1, f.__get__(1), super(B, B()), weakref.ref(f), sys._getframe(), f.__code__, B.f]
first = [addr(x) for x in made]
print(len(set(first)) == len(made))
trash = []
for i in range(300):
    trash.append(A())
    addr(trash[-1]); addr([i]); addr({i: i}); addr(i * 1.5)
print([type(x).__name__ for x, a in zip(made, first) if addr(x) != a])

# used by its address alone
for x in made:
    note(x)
    addr(trash[0]); addr([1, 2])
    print(type(x).__name__, is_(x), get() is x, text() == repr(x), addr(x) == addr(x))
l = [1, 2]; note(l); addr(1); l.append(3); print(get(), text())
l += [4]; get().append(5); print(l, is_(l))
b = B(); note(b); b.x = 1; print(text(), get().x, get().__dict__ is b.__dict__)
b.__class__ = A; print(is_(b), type(get()).__name__, addr(b) == addr(get()))

# it ends when nothing has it, not before
b = B(); w = weakref.ref(b); note(b); take(); r = w(); del r; give(); print(w() is b); del b; gc.collect(); print(w())
b = B(); w = weakref.ref(b); addr(b); addr(b.__dict__); del b; gc.collect(); print(w())
b = B(); w = weakref.ref(b); note(b); take(); addr(1); get(); del b; print(w() is get()); give(); gc.collect(); print(w())
o = [A() for _ in range(1000)]; a = [addr(x) for x in o]; print(len(set(a)), a == [addr(x) for x in o]); ws = [weakref.ref(x) for x in o]
del o, x; gc.collect(); print(sum(w() is not None for w in ws))
