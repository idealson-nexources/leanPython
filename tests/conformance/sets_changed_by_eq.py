# An __eq__ that changes the set in which something is looked for: the search goes on in the set as it is then.


class E:
    """Equal to those of the same number; all have one hash. `f` is run once, by the first comparison of the element that has it."""

    def __init__(self, n, f=None):
        self.n, self.f = n, f

    def __hash__(self):
        return 1

    def __eq__(self, o):
        log.append(f"{self}={o}")
        for z in self, o:
            f, z.f = z.f, None
            if f:
                f()
        return self.n == o.n

    def __repr__(self):
        return f"{self.n}"


def shown(x):
    if isinstance(x, (set, frozenset)):
        return type(x).__name__ + " " + " ".join(sorted(map(str, x)))
    return x


calls = {
    "in": lambda s, x: x in s,
    "add": lambda s, x: s.add(x),
    "discard": lambda s, x: s.discard(x),
    "remove": lambda s, x: s.remove(x),
    "|=": lambda s, x: s.__ior__({x}) is s,
    "-=": lambda s, x: s.__isub__({x}) is s,
    "&=": lambda s, x: s.__iand__({x}) is s,
    "^=": lambda s, x: s.__ixor__({x}) is s,
    "|": lambda s, x: s | {x},
    "-": lambda s, x: s - {x},
    "&": lambda s, x: s & {x},
    "^": lambda s, x: s ^ {x},
    "- of the other": lambda s, x: {x} - s,
    "- dict": lambda s, x: s.difference({x: 1}),
    "- list": lambda s, x: s.difference([x]),
    "- of many": lambda s, x: {x, *range(2, 20)}.difference(s),
    "& list": lambda s, x: s.intersection([x]),
    "& two": lambda s, x: s.intersection([x], [x]),
    "^ list": lambda s, x: s.symmetric_difference([x]),
    "isdisjoint": lambda s, x: s.isdisjoint({x}),
    "isdisjoint list": lambda s, x: s.isdisjoint([x]),
    "issubset": lambda s, x: {x}.issubset(s),
    "issubset list": lambda s, x: {x}.issubset(list(s)),
    "issuperset": lambda s, x: s.issuperset({x}),
    "issuperset list": lambda s, x: s.issuperset([x]),
    "==": lambda s, x: s == {x, E(1), E(3)},
    "<": lambda s, x: {x} < s,
    "update": lambda s, x: s.update([x], {x: 1}),
    "difference_update": lambda s, x: s.difference_update([x], {x}),
    "intersection_update": lambda s, x: s.intersection_update([x]),
    "symmetric_difference_update": lambda s, x: s.symmetric_difference_update([x]),
}
changes = {
    "replaced": lambda s: (s.clear(), s.update(range(100, 108))),
    "emptied": lambda s: s.clear(),
    "smaller": lambda s: s.pop(),
    "larger": lambda s: s.update(range(50, 80)),
    "one more": lambda s: s.add(7),
    "again": lambda s: (s.clear(), s.update([E(2), E(1), E(3)])),
}
for name, call in calls.items():
    for what, change in changes.items():
        for n in 1, 2, 3, 4:
            log = []
            s = set()
            for i in 1, 2, 3:
                s.add(E(i))
            log.clear()
            x = E(n, lambda: change(s))
            try:
                r = shown(call(s, x))
            except KeyError as e:
                r = f"KeyError {e}"
            print(name, what, n, r, shown(s) if len(s) < 20 else len(s), *log, sep="; ")

# the elements of the other set, too, are those that it has when their turn comes
for name in "union", "intersection", "difference", "symmetric_difference", "update", "difference_update", "issubset", "isdisjoint":
    for other in set, frozenset, list:
        log = []
        s = {E(1), E(3)}
        o = set()
        for i in 1, 2, 3:
            o.add(E(i))
        s.add(E(2))
        arg = o if other is set else other(o)
        log.clear()
        for x in o:
            x.f = lambda: (o.clear(), o.add(E(9)))
        r = getattr(s, name)(arg)
        print(name, other.__name__, shown(r), shown(s), shown(o), *log, sep="; ")

# and so are the keys of a dict
for name in "union", "intersection", "difference", "symmetric_difference", "update", "difference_update", "symmetric_difference_update", "isdisjoint":
    for change in lambda d: d.update({E(5): 0}), lambda d: d.clear(), lambda d: (d.pop(E(3)), d.update({E(6): 0})):
        log = []
        s = {E(1), E(4)}
        d = {E(1): 0, E(2): 0, E(3): 0}
        log.clear()
        x = next(iter(d))
        x.f = lambda: change(d)
        try:
            r = shown(getattr(s, name)(d))
        except RuntimeError as e:
            r = e
        print(name, "dict", r, shown(s), shown(d), *log, sep="; ")

# a set stands for the frozenset with the same elements only where one element is asked for
for f in (lambda s: set() in s, lambda s: s.remove(set()), lambda s: s.discard(set()), lambda s: s.issuperset([set()]), lambda s: s.isdisjoint([set()]),
          lambda s: s.intersection([set()]), lambda s: s.add(set())):
    try:
        print(f({frozenset()}))
    except TypeError as e:
        print("TypeError:", e)


class S(set):
    def __iter__(self):
        return iter("xyz")


print({"x"}.isdisjoint(S("ab")), {"a"}.isdisjoint(S("ab")), sorted({"x"} | S("ab")), {"x"} & S("ab"), {"a"} <= S("ab"))
