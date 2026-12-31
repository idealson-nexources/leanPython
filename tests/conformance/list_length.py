"""`len` of an exact list, at the edges: what `LeanPython/VM/KernelLen.lean` proves of the C behind it, seen from Python (docs/native-length.md)."""
import operator


def count(xs):
    return len(xs)


def show(what, call):
    try:
        got = call()
        print(what, type(got).__name__, got)
    except BaseException as e:
        print(what, type(e).__name__, e)


# sizes about those where a representation changes: none, one, bytes, blocks of memory, the largest array that a push does not copy
for n in [0, 1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 31, 32, 33, 127, 128, 129, 255, 256, 257, 4095, 4096, 4097, 65535, 65536, 65537, 131071, 131072, 131073, 1 << 20]:
    made = [None] * n, list(range(n)), [k for k in range(n)]
    print(n, [count(xs) == len(xs) == operator.length_hint(xs) == xs.__len__() == n for xs in made])

# every size on the way, up and down
xs, up, down = [], [], []
for k in range(600):
    up.append(count(xs) == k)
    xs.append(k)
while xs:
    down.append(count(xs) == len(down) * -1 + 600)
    xs.pop()
print(all(up), all(down), len(up), len(down), count(xs))

# other holders: a name, an item, an argument, a closure, a frame that waits
xs = [1, 2, 3]
ys = xs
box = [xs, xs, (xs,), {"k": xs}]
wait = (count(xs) for _ in range(3))
print(count(xs), count(ys), count(box), count(box[0]), count(box[3]["k"]), next(wait))
ys += [4]
print(count(xs), count(ys), next(wait), xs is ys)
xs = xs + [5]
print(count(xs), count(ys), next(wait), xs is ys)

# emptied, cut, itself, and only reachable from itself
ys.clear()
print(count(ys), count(box[0]))
ys[:] = range(10)
del ys[2:7]
print(count(ys), count(box[1]))
ys.append(ys)
ys.append(ys[-1])
print(count(ys), count(ys[-1]), ys[-1] is ys)
print(count([[], [[]], [[[]]]]), count([]), count([[]]))

# while it is walked, sorted or compared
xs = [3, 1, 2]
seen = []
for x in xs:
    seen.append(count(xs))
    if len(xs) < 6:
        xs.append(x)
print(seen, count(xs))
xs = [3, 1, 2]
seen = []
xs.sort(key=lambda x: (seen.append(count(xs)), x)[1])
print(seen, count(xs))

# the result is an integer like another
n = count([0] * 300)
print(n is n, n + 1, -n, n == 300.0, hash(n) == 300, bool(count([])), type(n) is int)


# not an exact list: a subclass, with or without its own answer
class L(list):
    pass


class M(list):
    def __len__(self):
        return self.answer


print(count(L([1, 2])), count(L()), list.__len__(L([1, 2])))
m = M([1, 2, 3])
for m.answer in [0, 7, True, 1 << 62, (1 << 63) - 1]:
    show("own " + repr(m.answer), lambda: count(m))
print(list.__len__(m))
# an answer that does not fit, or is none
for m.answer in [1 << 63, 1 << 64, 1 << 100, -1, -(1 << 63), -(1 << 100), 2.0, "3", None]:
    show("own " + repr(m.answer), lambda: count(m))

# not a list
for what, x in {"tuple": (1, 2), "str": "abc", "wide": "a\ud800", "bytes": b"ab", "dict": {1: 2}, "set": {1, 2, 3}, "range": range(5), "long range": range(1 << 62), "bytearray": bytearray(4), "memoryview": memoryview(b"abcde")}.items():
    show(what, lambda: count(x))
for what, x in {"int": 3, "big": 1 << 70, "None": None, "float": 1.5, "type": list, "iterator": iter([1]), "generator": (x for x in []), "function": count, "object": object(), "longer range": range(1 << 63)}.items():
    show(what, lambda: count(x))
show("list.__len__ of a tuple", lambda: list.__len__((1, 2)))
show("no argument", lambda: len())
show("two arguments", lambda: len([], []))
show("a keyword", lambda: len(obj=[]))
