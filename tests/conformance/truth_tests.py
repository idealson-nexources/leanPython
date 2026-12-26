"""How often a test asks for the truth of an object, and where a traceback puts an error in it"""
import traceback
class X:
    def __bool__(s): raise ValueError
x = X()
def show(f):
    try: f()
    except ValueError as e:
        t = e.__traceback__.tb_next
        print(f.__name__, t.tb_lineno, *[l.strip() for l in traceback.format_tb(t)[0].split("\n")[1:3]], sep=" | ")
def a(): return 1 if x else 2
def b():
    y = x
    return 1 if y else 2
def c():
    y = x
    if y: pass
def d():
    y = x
    while y: pass
def e():
    y = x
    if not y: pass
def f():
    y = x
    if 1 < 2 and y: pass
def g():
    y = x
    return y and 1
def h():
    y = x
    return y or 1
def i():
    y = x
    return not y
def j():
    y = x
    return [1 for z in (1,) if y]
def k():
    y = x
    return [1 for z in (y,) if z]
def l():
    y = x
    assert y
def m():
    y = x
    if (
        1 and
        y
    ): pass
def n():
    y = [x]
    if y[0]: pass
def o():
    y = lambda: x
    if y(): pass
def p():
    y = x
    y.a = x
    if y.a: pass
def q():
    y = x
    def r():
        if y: pass
    r()
def r():
    y = x
    match 1:
        case 1 if y: pass
def s():
    y = x
    return (y and 1) + 2
def t():
    if (z := x): pass
class K:
    def u(self):
        if self: pass
    __bool__ = X.__bool__
def u(): 
    y = x
    list(1 for z in (1,) if y)
for v in (a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s,t,u,K().u): show(v)

class Y:
    def __init__(s, v): s.v = v; s.n = 0
    def __bool__(s): s.n += 1; return s.v
def times(name, g):
    out = []
    for v in (0, 1):
        y, z = Y(bool(v)), Y(bool(v)); g(y, z); out.append((y.n, z.n))
    print(name, *out)
times("not and", lambda y, z: not (y and z))
times("not or", lambda y, z: not (y or z))
times("not not", lambda y, z: not not y)
times("if not and", lambda y, z: 1 if not (y and z) else 2)
times("if ite", lambda y, z: 1 if (y if z else z) else 2)
times("if ite and", lambda y, z: 1 if ((y and z) if 1 < y.n + 5 else z) else 2)
times("not ite", lambda y, z: not (y if y else z))
times("and and", lambda y, z: (y and z) and 1)
times("and or", lambda y, z: (y and z) or 1)
times("or and", lambda y, z: (y or z) and 1)
times("or or", lambda y, z: (y or z) or 1)
times("and3", lambda y, z: y and z and 1)
times("and ite", lambda y, z: (y if y else z) and 1)
times("ite in and in if", lambda y, z: 1 if y and (z if y else y) else 2)
times("not cmp", lambda y, z: not (y == 1))
times("comp", lambda y, z: [1 for _ in [1] if not (y and z)])
times("walrus", lambda y, z: 1 if (w := y and z) else 2)
times("walrus2", lambda y, z: not (w := y and z))
times("and w", lambda y, z: (w := y and z) and 2)
times("not list", lambda y, z: not [y and z])
times("last", lambda y, z: 1 and (y and z) or 3)
times("last2", lambda y, z: 0 or (y or z) and 3)
times("last3", lambda y, z: 1 and (y or z) and 3)
times("last4", lambda y, z: 1 and (y or (z and y)))
