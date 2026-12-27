import ends


class T:
    def __init__(self, name):
        self.name = name

    def __del__(self):
        print(self.name, end=" ")


class Box:
    pass


def three():
    return T("a"), T("b"), T("c")


def box():
    b = Box()
    b.x, b.y, b.z = three()
    return b


def fails(n=2):
    a, b, c = three()
    if n:
        d = T(n)
        fails(n - 1)
    raise ValueError


def handles():
    x = T("x")
    try:
        fails(1)
    except ValueError as e:
        raise KeyError from e


def wait():
    a, b, c = three()
    yield 1


def started():
    g = wait()
    next(g)
    return g


for name in "tuple", "list", "dict":
    print(name, end=": ")
    getattr(ends, name)(T)
    print()
for make in three, box, started, lambda: list(three()), lambda: dict(zip("xyz", three())), lambda: [three(), box()], lambda: (three(), [box()]), lambda: three().__len__:
    for look in (), (lambda x: None,), (repr,), (dir,):
        ends.drop(make, *look)
        print("|", end=" ")
    print()
for f_ in fails, handles:
    for how in ends.raised, ends.fetched:
        how(f_)
        print("|")
