def counter():
    n = 0
    def inc():
        nonlocal n
        n += 1
        return n
    def get():
        return n
    return inc, get
i, g = counter()
i(); i()
print(g(), i(), g())
fs = [lambda: k for k in range(3)]
print([f() for f in fs])
def late():
    def f(): return y
    y = 10
    return f()
print(late())
def mutual():
    def even(n): return n == 0 or odd(n - 1)
    def odd(n): return n != 0 and even(n - 1)
    return even(10), odd(7)
print(mutual())
x = "global"
def show(): return x
def dyn():
    x = "local"
    return show()
print(dyn())
class A:
    x = "class"
    def m(self): return x
print(A().m())
def unbound():
    try:
        print(zz)
        zz = 1
    except UnboundLocalError as e:
        print(type(e).__name__, e)
unbound()
def deco(*a, **k):
    def w(f):
        def g(*args, **kw):
            return (a, k, f(*args, **kw))
        return g
    return w
@deco(1, z=2)
def h(a, b=3, *c, d=4, **e): return a, b, c, d, e
print(h(1), h(1, 2, 3, 4, d=5, q=6))
def defaults(a, l=[]):
    l.append(a); return l
defaults(1); print(defaults(2))
def loop():
    acc = []
    for i in range(3):
        def f(i=i): return i
        acc.append(f)
    return [f() for f in acc]
print(loop())
def g1():
    global newg
    newg = 5
g1(); print(newg)
print([y for y in range(3) if (last := y) > 0], last)
fact = lambda n: 1 if n < 2 else n * fact(n - 1)
print(fact(30))
