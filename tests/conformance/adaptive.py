"""Specialized instructions: what `dis` shows of code that ran."""
import dis
import io


def forms(f):
    code = f if hasattr(f, "co_code") else f.__code__
    return [i.opname for i in dis.get_instructions(code, adaptive=True)]


def shows(f, *args, times=60, prepare=None):
    for _ in range(times):
        f(*args)
    special = [n for n in forms(f) if n in dis._all_opmap and n not in dis.opmap]
    print(f.__name__, special)


def add(a, b):
    return a + b


def pieces(a, b):
    s = "x"
    s += a
    return s, a - b if a != b else a


shows(add, 1, 2)
shows(add, 1.5, 2.5)
shows(add, "a", "b")
shows(add, [1], [2])


def cold(a, b):
    c = a
    d = b
    return c * d


print("cold", forms(cold))


def text(a):
    s = "x"
    s += a
    s = s + a
    return s


shows(text, "y")


def arith(a, b):
    a - b, a * b, a // b
    return a < b, a == b


shows(arith, 5, 7)
shows(arith, 5.5, 7.5)
shows(arith, 1 << 40, 1 << 41)


def items(l, t, d):
    l[0], t[1], d["k"], l[-1]
    l[1] = 3
    d["k"] = 4
    a, b = t
    a, b = l
    a, b, c = "xyz"


shows(items, [1, 2], (3, 4), {"k": 1})


def three(t):
    a, b, c = t


shows(three, (1, 2, 3))


def loops(n):
    for x in range(n):
        pass
    for x in [1, 2]:
        pass
    for x in (1, 2):
        pass
    for x in (y for y in "ab"):
        pass
    for x in {1: 2}:
        pass


shows(loops, 5)


class P:
    k = 3
    __slots__ = ("s", "__dict__")

    def __init__(self):
        self.v = 1
        self.s = 2

    def m(self):
        return self.v

    @property
    def p(self):
        return self.s

    def __getitem__(self, i):
        return i


class G:
    def __getattribute__(self, n):
        return n


class D(P):
    def m(self):
        return super().m()

    def kind(self):
        return super().k


def attrs(o):
    o.v
    o.s
    o.p
    o.m()
    o.__class__
    o[3]
    o.k


shows(attrs, P())
shows(P.__init__, P())
shows(D.m, D())
shows(D.kind, D())


def others(g, d):
    g.x
    d.v
    P.k
    P.m
    dis.dis
    d.f = 3


class Big:
    pass


big = Big()
for i in range(40):
    setattr(big, f"a{i}", i)
big.v = big.f = 1
shows(others, G(), big)


def f0():
    pass


def f1(a, b=2):
    pass


def f2(*a):
    pass


def calls(o, l):
    f0()
    f1(1)
    f1(1, 2)
    f2()
    len(l)
    isinstance(l, list)
    abs(3)
    print(end="")
    getattr(l, "append")
    str(1)
    type(l)
    tuple(l)
    list(l)
    int(1)
    dict(a=1)
    l.append(1)
    l.pop()
    l.count(1)
    x = l.append(1)
    l.sort()
    l.index(1)
    l.clear()
    m = o.m
    m()
    P()


shows(calls, P(), [])


def names():
    P, len, undefined_later


undefined_later = 1
shows(names)


async def co():
    pass


def give():
    yield from gen()


def gen():
    yield 1


async def waits():
    await co()


def drive():
    for _ in give():
        pass
    try:
        waits().send(None)
    except StopIteration:
        pass


for _ in range(60):
    drive()
print("SEND_GEN" in forms(give), "SEND_GEN" in forms(waits))


# other types: the form stays for a while, then changes
def change(a, b):
    return a + b


shows(change, 1, 2, times=10)
shows(change, "a", "b", times=20)
shows(change, "a", "b", times=60)
shows(change, [], [], times=60)
shows(change, 1, 2, times=100)


def owner(o):
    return o.v


p = P()
shows(owner, p)
P.extra = 1
shows(owner, p, times=1)
P.v = property(lambda self: 5)
shows(owner, p, times=60)
print(owner(p))
del P.v


def replaced(x):
    return add(x, x)


shows(replaced, 1)
add.__defaults__ = (1,)
shows(replaced, 1, times=1)
shows(replaced, 1, times=60)

out = io.StringIO()
dis.dis(three, adaptive=True, file=out)
print("UNPACK_SEQUENCE_TUPLE" in out.getvalue(), three.__code__.co_code == three.__code__._co_code_adaptive)
print([(i.opname, i.arg) for i in dis.get_instructions(add, show_caches=True, adaptive=True)][:5])
code = three.__code__.replace(co_name="other")
print(forms(code))
