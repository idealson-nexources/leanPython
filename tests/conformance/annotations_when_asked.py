# The annotations of a function: a tuple of names and values until somebody asks for the dict
import copy
import functools
import gc
import typing


def kinds(f):
    return sorted(type(r).__name__ for r in gc.get_referents(f))


def plain(x, y=1): return x
def noted(x: int, *args: "text", k: list = None, **kw: 3) -> str: return x


async def later(a: 1): pass


class C:
    def __private(self, __x: int): pass
    def m(self, a: "C") -> None: pass


exec("""from __future__ import annotations
def text(a: x + 1, *b: [y]) -> (lambda: 0): pass
""")
star = []
exec("def g(*args: *star[0]): pass", {"star": [[int]]}, ns := {})

for f in plain, noted, later, C.m, C._C__private, text, ns["g"]:
    print(f.__name__, kinds(f).count("tuple"), kinds(f).count("dict"))
    a = f.__annotations__
    print(a, a is f.__annotations__, kinds(f).count("tuple"), kinds(f).count("dict"))

order = []
def say(x):
    order.append(x)
    return x
def many(a: say(1) = say("default"), *, b: say(2) = say("key")) -> say(3): pass
print(order, many.__annotations__)


def one(x: int): pass
one.__annotations__["y"] = 2
print(one.__annotations__)
del one.__annotations__
print(one.__annotations__)
def two(x: int): pass
two.__annotations__ = None
print(two.__annotations__)
def three(x: int): pass
three.__annotations__ = d = {"z": 1}
print(three.__annotations__ is d)
try:
    three.__annotations__ = ("x", int)
except TypeError as e:
    print(e)


def outer(x: int) -> str: pass
@functools.wraps(outer)
def inner(*a): pass
print(inner.__annotations__, inner.__annotations__ is outer.__annotations__)
print(typing.get_type_hints(noted.__get__(1)) if 0 else typing.get_type_hints(C.m), copy.copy(outer) is outer)
print(C().m.__annotations__ is C.m.__annotations__)


def keeps():
    big = [0]
    big.append(big)
    def f(x: big): pass
    return f
f = keeps()
assert len(gc.get_referrers(f)) >= 1
del f
print(gc.collect() > 0)
