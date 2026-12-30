# Several writes in one statement, a write that reads first, and one list under two names (LeanPython/VM/KernelMutate.lean)


def cross(xs, ys, i, j):
    xs[i], ys[j] = ys[j], xs[i]
    return xs


def both(xs, ys, i, j, v):
    xs[i], ys[j] = v, v
    return xs


def bump(xs, ys, i, v):
    xs[i] += v
    return ys[i]


def watch(xs, ys, i, v):
    a = ys[i]
    xs[i] = v
    return [a, ys[i], len(ys)]


def late(xs, ys, i, v):
    xs[i] = v
    a = ys[i]
    return [a, ys[i], len(ys)]


def copied(xs, ys, i, v):
    xs = xs[:]
    xs[i] = v
    return [ys[i], ys[i], len(ys)]


def apart(xs, ys, i, j):
    xs[i] = ys[j]
    ys[j] = xs[i]
    return xs


def moving(xs):
    xs[0], xs[xs[0]] = 2, 9
    return xs


def same(xs, i):
    xs[i], xs[i] = 1, 2
    return xs


def show(f, *args):
    try:
        print(f.__name__, f(*args), end=" ")
    except IndexError as e:
        print(f.__name__, "IndexError:", e, end=" ")
    print(args)


for f in cross, apart:
    for i, j in (0, 1), (-1, 0), (1, 1), (5, 0), (0, 5):
        one = [1, 2, 3]
        show(f, one, one, i, j)
        show(f, [1, 2, 3], [4, 5], i, j)
for i, j in (0, 1), (0, 5), (5, 0), (0, -9), (0, 2**70):
    one = [1, 2]
    show(both, one, one, i, j, 7)
    show(both, [1, 2], [3, 4], i, j, 7)
for i in 0, -1, 9, 2**70:
    one = [1, 2]
    show(bump, one, one, i, 2**65)
    for f in watch, late, copied:
        one = [1, 2]
        show(f, one, one, i, 7)
        show(f, [1, 2], [3, 4], i, 7)
show(moving, [1, 0, 0])
show(same, [0, 0], -1)


class Noisy(list):
    def __getitem__(self, i):
        print("get", i, end="; ")
        return super().__getitem__(i)

    def __setitem__(self, i, v):
        print("set", i, v, end="; ")
        super().__setitem__(i, v)


one = Noisy([1, 2])
show(cross, one, one, 0, 1)
show(bump, one, one, 0, 10)
show(watch, one, one, 0, 7)
