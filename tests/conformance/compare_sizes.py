# Sets and views of dicts of different sizes are compared without a look at their items; `is` goes before `==` in `operator.indexOf`.
import operator

log = []


class K:
    def __init__(self, v): self.v = v
    def __hash__(self): return 1
    def __eq__(self, other): log.append((self.v, other.v)); return self.v == other.v


def show(name, f, *a):
    log.clear()
    print(name, f(*a), len(log))


a, b, c = [K(1), K(2)], [K(1), K(2), K(3)], [K(4)]
for make in set, frozenset, lambda x: dict.fromkeys(x).keys(), lambda x: {k: k.v for k in x}.items():
    x, y, z = make(a), make(b), make(c)
    for f in operator.eq, operator.ne, operator.lt, operator.le, operator.gt, operator.ge:
        for p, q in (x, y), (y, x), (x, z), (z, x):
            # how many comparisons a search takes when the sizes allow one is not told by the language
            log.clear()
            r = f(p, q)
            print(f.__name__, r, bool(log))
show("issubset", set(b).issubset, set(a))
show("issuperset", set(a).issuperset, set(b))
show("indexOf", operator.indexOf, a, a[1])
show("countOf", operator.countOf, a, a[0])
