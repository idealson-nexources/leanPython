# A finalizer sees the function and the line whose statement released the object, the last one of a body included.
import sys
class D:
    def __init__(s, n): s.n = n
    def __del__(s):
        f = sys._getframe(1); print(s.n, f.f_code.co_name, f.f_lineno)
def a():
    x = D("a")
    x = None
def b():
    D("b")
def c():
    x = D("c")
    del x
def d():
    x = D("local")
def e():
    x = [D("e")]
    x.clear()
    return 5
def f():
    x = [D("f")]
    return x.clear()
def g():
    if 1:
        x = D("g")
        x = 1
def h():
    try:
        x = D("h")
    finally:
        x = 1
def i():
    for x in [D("i")]:
        pass
    x = 2
def l():
    def inner():
        x = D("l")
        x = 3
    inner()
    y = 1
class M:
    x = D("m")
    x = 1
for q in a, b, c, d, e, f, g, h, i, l: q()
x = D("mod")
x = 1
lam = lambda z: z.clear()
lam([D("lam")])
