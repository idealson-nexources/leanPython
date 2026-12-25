# list.sort and sorted: which comparisons are made, in which order, and what a list is after an exception
import functools
import hashlib
import random

nan = float("nan")
random.seed(5)


def short(x):
    t = repr(x)
    return t if len(t) < 60 else hashlib.md5(t.encode()).hexdigest()[:12]


log = []


class NoOrder:
    def __init__(self, n):
        self.n = n

    def __lt__(self, other):
        log.append((self.n, other.n))
        return (self.n * 7 + other.n * 3) % 5 < 2

    def __repr__(self):
        return str(self.n)


class Order(NoOrder):
    def __lt__(self, other):
        log.append((self.n, other.n))
        return self.n < other.n


class Stop(NoOrder):
    left = 0

    def __lt__(self, other):
        Stop.left -= 1
        if Stop.left < 0:
            raise KeyError(self.n, other.n)
        return self.n < other.n


print("numbers without an order")
print(sorted([3, nan, 1, 2]), sorted([nan, 3.0, 1.0, nan, 2.0]), sorted([3.0, 1.0, nan, 2.0, 0.5], reverse=True))
for n in (2, 3, 5, 10, 40, 63, 64, 65, 100, 300, 1000):
    a = [random.choice([nan, random.random(), random.randrange(10)]) for i in range(n)]
    print(n, short(sorted(a)), short(sorted(a, reverse=True)), short(sorted(range(n), key=a.__getitem__)), short(sorted((x, i) for i, x in enumerate(a))))

print("comparisons")
for n in (2, 3, 5, 10, 40, 63, 64, 65, 100, 300, 1000):
    any_ = [random.randrange(n) for i in range(n)]
    shapes = {"any": any_, "up": range(n), "down": range(n)[::-1], "same": [1] * n, "saw": [i % 40 for i in range(n)], "two": [*range(0, n, 2), *range(1, n, 2)]}
    for name, items in shapes.items():
        for cls in (NoOrder, Order):
            for reverse in (False, True):
                log.clear()
                out = sorted(map(cls, items), reverse=reverse)
                print(n, name, cls.__name__, reverse, short(out), len(log), short(log))

print("calls of key")
calls = []


def key(x):
    calls.append(x)
    return -x


print(sorted([3, 1, 2], key=key), calls)
calls.clear()
print(sorted([3, 1, 2], key=key, reverse=True), calls)
pairs = [(1, "a"), (0, "b"), (1, "c"), (0, "d")]
print(sorted(pairs, key=lambda p: p[0]), sorted(pairs, key=lambda p: p[0], reverse=True))

print("exceptions")
for left in (0, 1, 3, 10, 30, 100, 200, 400):
    for reverse in (False, True):
        random.seed(left)
        a = [Stop(random.randrange(100)) for i in range(90)]
        Stop.left = left
        try:
            a.sort(reverse=reverse)
        except KeyError as e:
            print(left, reverse, e, short(a))
a = [5, 3, "a", 1, 4]
try:
    a.sort()
except TypeError as e:
    print(e, a)
a = [5, 3, 0, 1, 4]
try:
    a.sort(key=lambda x: 1 // x)
except ZeroDivisionError as e:
    print(e, a)

print("a list that changes")


class Changes(Order):
    def __lt__(self, other):
        a.append(7)
        return self.n < other.n


a = [Changes(i) for i in (3, 1, 2)]
try:
    a.sort()
except ValueError as e:
    print(e, a)
a = [3, 1, 2]
try:
    a.sort(key=lambda x: a.append(x) or x)
except ValueError as e:
    print(e, a)

for name, act in {"clear": lambda a: a.clear(), "sort": lambda a: a.sort(), "append and pop": lambda a: (a.append(1), a.pop()), "reverse": lambda a: a.reverse(),
                  "extend by nothing": lambda a: a.extend([]), "slice": lambda a: a.__setitem__(slice(None), []), "init": lambda a: a.__init__([]), "init with items": lambda a: a.__init__([1]),
                  "+=": lambda a: a.__iadd__([]), "*=": lambda a: a.__imul__(0)}.items():
    a = [3, 1, 2]
    try:
        a.sort(key=lambda x: act(a) and None or x)
        print(name, a)
    except ValueError as e:
        print(name, e, a)

print("NotImplemented")


class Shy:
    def __init__(self, n):
        self.n = n

    def __lt__(self, other):
        log.append(("lt", self.n, other.n))
        return NotImplemented

    def __gt__(self, other):
        log.append(("gt", self.n, other.n))
        return self.n > other.n


class Other(Shy):
    pass


for items in ([Shy(2), Shy(1), Shy(3)], [Shy(2), Other(1), Shy(3)]):
    log.clear()
    print([x.n for x in sorted(items)], log)
print(sorted([3, 1, 2], key=functools.cmp_to_key(lambda x, y: log.append((x, y)) or x - y)), log[-4:])
