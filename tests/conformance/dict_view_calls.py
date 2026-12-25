# Views of dicts and sets: which keys are hashed and compared, in which order; items whose values have no hash
import operator

log = []


class K:
    def __init__(self, n, side=""):
        self.n, self.side = n, side

    def __hash__(self):
        log.append(f"h{self.n}{self.side}")
        return hash(self.n)

    def __eq__(self, other):
        log.append(f"{self.n}{self.side}={other.n}{other.side}")
        return self.n == other.n

    def __repr__(self):
        return f"K{self.n}{self.side}"


def show(name, f):
    log.clear()
    try:
        r = f()
        r = sorted(r, key=repr) if isinstance(r, (set, frozenset)) else r
    except Exception as e:
        r = f"{type(e).__name__}: {e}"
    print(name, r, " ".join(log))


ops = [operator.eq, operator.ne, operator.lt, operator.le, operator.gt, operator.ge, operator.or_, operator.and_, operator.sub, operator.xor]
for one, two in (([1, 2, 3], [1, 2, 3]), ([1, 2], [3, 2, 1]), ([1, 2, 3], [2]), ([1, 2, 3], [1, 2, 4]), ([], [1]), ([3, 1], [4, 5, 6])):
    a = {K(n, "a"): n for n in one}
    b = {K(n, "b"): n for n in two}
    c = {K(n, "c") for n in two}
    f = frozenset(c)
    sides = {"keys-keys": (a.keys(), b.keys()), "keys-set": (a.keys(), c), "set-keys": (c, a.keys()), "keys-frozenset": (a.keys(), f), "items-items": (a.items(), b.items()),
             "keys-items": (a.keys(), b.items())}
    for name, (x, y) in sides.items():
        for op in ops:
            show(f"{one} {two} {name} {op.__name__}", lambda: op(x, y))
        if name != "set-keys":
            show(f"{one} {two} {name} isdisjoint", lambda: x.isdisjoint(y))
    show(f"{one} {two} keys-list isdisjoint", lambda: a.keys().isdisjoint(list(b)))
    for op in ops[6:]:
        show(f"{one} {two} keys-list {op.__name__}", lambda: op(a.keys(), list(b)))
        show(f"{one} {two} list-keys {op.__name__}", lambda: op(list(b), a.keys()))

print("values without a hash")
x, y = {1: [1], 2: [2]}, {2: [2], 1: [1]}
print(x.items() == y.items(), x.items() <= y.items(), x.items() < y.items(), x.items().isdisjoint(y.items()), {1: []}.items().isdisjoint(y.items()))
print({(1, 1)} < x.items(), x.items() >= set(), x.items() != {1}, x.items() > {(1, 1)})
show("== set", lambda: x.items() == {(1, 1), (2, 2)})
show("|", lambda: x.items() | y.items())
show("&", lambda: x.items() & y.items())

print("values of a view are no set")
print(x.values() == y.values(), x.keys() == [1, 2], x.keys() == x.values())
show("<", lambda: x.keys() < [1])
show("< values", lambda: x.keys() < y.values())


class Grows(K):
    __hash__ = K.__hash__

    def __eq__(self, other):
        x[len(x) + 100] = 0
        return True


print("a dict that changes")
x = {Grows(1): 1, Grows(2): 2}
y = {Grows(1): 1, Grows(2): 2}
show("==", lambda: x.keys() == y.keys())

print("subclasses")


class S(set):
    def __contains__(self, item):
        log.append(f"in{item}")
        return super().__contains__(item)

    def __len__(self):
        log.append("len")
        return super().__len__()


s = S([1, 2, 3])
x = {1: 0, 2: 0, 3: 0}
for op in ops[:6]:
    show(op.__name__, lambda: op(x.keys(), s))
show("isdisjoint", lambda: x.keys().isdisjoint(s))
show("isdisjoint", lambda: {5: 0}.keys().isdisjoint(s))
