# sys.getrefcount of numbers, texts and other immutable values. Texts that the compiler interned are left out: CPython says that they never die.
import sys
from sys import getrefcount as r
B = 0xFFFFFFFF
print("single", *[r(x) == B for x in (0, 256, -5, 257, "", b"", (), "\xe9", "\u0101", b"a", None, True, ..., NotImplemented)])
def f(x): return r(x)
v = 1.25 * int("4"); t = (v, v); d = {v: v}; print("held", r(v), f(v))
big = 10 ** int("30"); s = {big}; l = [big] * 5; print(r(big)); del l; print(r(big)); s.clear(); print(r(big))
w = "".join(["not ", "a name"]); print(r(w)); k = [w] * 3; print(r(w)); o = {w: 1}; print(r(w)); del k, o; print(r(w))
z = complex("1+2j"); a = range(int("3")); c = slice(int("1000"), 2); print(r(z), r(a), r(c)); y = [z, a, c]; print(r(z), r(a), r(c))
print(r(w + "x"), r(big + 1), r(v * 2))
class K: pass
e = K(); e.x = big; print(r(big)); del e; print(r(big))
def g(*p, **q): return r(p[0]), r(q["m"])
print(g(big, m=w))
