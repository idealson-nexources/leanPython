# Big lists and dicts that a program fills, cuts and shuffles between collections: what they no longer lead to ends, and nothing else does.
import gc
import random
import weakref


class Items(list):
    pass


class Node:
    pass


def ring(kind):
    a = Items()
    b = Node()
    b.other = a
    a.append((b, kind))
    return a


def grow(big, n):
    for i in range(n):
        big.append(Items((i,)))


def fill(n):
    return len([Items((i,)) for i in range(n)])


rng = random.Random(5)
for kind in ["cut", "replace", "swap", "nested", "sort", "dict", "two"]:
    big = Items()
    other = Items()
    table = {}
    grow(big, 30000)
    rings = []
    for i in range(40):
        r = ring(i)
        rings.append(weakref.ref(r))
        big.insert(rng.randrange(len(big)), (("in", r),) if i % 3 else r)
        table[i] = r if kind == "dict" else None
    del r
    at = [i for i, x in enumerate(big) if type(x) is tuple or type(x[0]) is tuple]
    for turn in range(4):
        grow(big, 60000)
        for i in at[turn * 5:turn * 5 + 5]:
            if kind == "cut":
                # the others move
                j = next(j for j, x in enumerate(big) if type(x) is tuple or len(x) == 1 and type(x[0]) is tuple)
                del big[j]
            elif kind == "replace":
                big[i] = Items((i,))
            elif kind == "swap":
                big[i], big[i + 1] = big[i + 1], big[i]
            elif kind == "nested":
                big[i] = [[[[[big[i]]]]]]
            elif kind == "two":
                other.append(big[i])
                big[i] = None
        if kind == "sort":
            big.sort(key=lambda x: type(x) is tuple)
        if kind == "dict":
            del table[turn]
        fill(100000)
    gc.collect()
    print(kind, len(big), sum(r() is not None for r in rings), sum(type(x) is Items for x in big))
    del big[len(big) // 2:]
    fill(150000)
    gc.collect()
    print(kind, sum(r() is not None for r in rings))
    big.clear()
    other.clear()
    table.clear()
    fill(150000)
    gc.collect()
    print(kind, sum(r() is not None for r in rings))
