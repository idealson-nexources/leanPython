from refs import Thing, of


class Sub(Thing): pass


def see(x): return x.none(), x.var(), x.kw(a=1), x.fast(1, 2)
def one(c):
    x = c()
    print(x.none(), x.var(1), x.kw(), x.kw(a=1), x.fast())
def two(c):
    x = c(); y = x
    print(x.none(), x.var(1), x.kw(), x.fast(), y.none())
    del y
    print(x.none())
def held(c):
    x = c(); l = [x] * 3
    print(x.none(), l[0].none()); l.pop(); print(x.none()); d = {"a": x}; print(d["a"].var()); t = (x,); print(x.fast())
# more than one, which some code takes for the leave to change an object in place
def fresh(c): print(c().none() < 3, c().var() < 3, [c()][0].none() < 3)
def bound(c):
    x = c(); f = x.none
    print(f(), f(), x.none())
def inner(c):
    x = c()
    def f(): return x.none()
    print(f(), x.none(), see(x), [x.none() for _ in range(2)], Thing.none(x))
class Box: pass
def attr(c):
    b = Box(); b.x = c(); print(b.x.none(), b.x.var()); y = b.x; print(y.none())
def times(c):
    x = c()
    for i in range(3): x.none(); of(x); x + 1
    print(x.none())
for c in Thing, Sub:
    for f in one, two, held, fresh, bound, inner, attr, times: f(c)
x = Thing(); print(x.none(), x.var()); y = x; print(x.none())
def paths():
    x = Thing(); f = x.none
    print(f(), getattr(x, "none")(), list(map(Thing.none, [x])), Thing.none(x), (lambda *a: x.none(*a))(), x.var(*[1, 2]), x.kw(**{"a": 1}))
    print([m() for m in (x.none, x.var)], x.__class__.none(x), getattr(x, "var")(1, 2), getattr(x, "kw")(a=1))
paths()
