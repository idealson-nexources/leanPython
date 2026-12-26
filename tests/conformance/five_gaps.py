# Garbage counted with instances of subclasses of dict, list…; lines of a code object that was replaced; snapshots of tracemalloc; host names of a subclass of str
import collections
import gc
import linecache
import socket
import sys
import tracemalloc


class D(dict): pass
class DS(dict): __slots__ = ("me",)
class L(list): pass
class S(set): pass
class T(tuple): pass
class F(frozenset): pass
class DQ(collections.deque): pass
class E(Exception): pass
class N: pass
class NS: __slots__ = ("me", "x")


def itself(c, *a):
    def f():
        x = c(*a)
        x.me = x
    return f


def within(make):
    def f():
        x = NS()
        x.me = x
        x.x = make(x)
    return f


def shown():
    x = D()
    x.me = x
    vars(x)["other"] = 1


cases = {c.__name__: itself(c) for c in (D, L, S, T, F, DQ, E, N, NS)}
cases |= {
    "E(1)": itself(E, 1),
    "vars": shown,
    "in D": within(lambda x: D(a=[x])),
    "in S": within(lambda x: S([x])),
    "in F": within(lambda x: F([x])),
    "in T": within(lambda x: T([x])),
    "in DS": within(lambda x: DS({1: x})),
    "in dict": within(lambda x: {1: x}),
    "in defaultdict": within(lambda x: collections.defaultdict(None, {1: x})),
    "in OrderedDict": within(lambda x: collections.OrderedDict({1: x})),
}
for name, f in cases.items():
    f()
    gc.collect()
    gc.collect()
    f()
    n = gc.collect()
    gc.set_debug(gc.DEBUG_SAVEALL)
    f()
    gc.collect()
    gc.set_debug(0)
    print(name, n, sorted(type(x).__name__ for x in gc.garbage))
    for x in gc.garbage:
        if type(x) is D and name in ("D", "vars"):
            print("   its dict is there:", any(y is vars(x) for y in gc.garbage))
    x = None
    gc.garbage.clear()


def lines(f, *a):
    try:
        f(*a)
    except ZeroDivisionError as e:
        t = e.__traceback__.tb_next
        out = []
        while t:
            out.append((t.tb_lineno, t.tb_frame.f_lineno, t.tb_frame.f_code.co_firstlineno))
            t = t.tb_next
        return out


def g(x):
    y = [
        x,
        1 / x,
    ]
    return y


def gen(x):
    yield sys._getframe().f_lineno
    1 / x


print("-- code")
base = g.__code__.co_firstlineno
print([(a - base, b - base, c - base) for a, b, c in lines(g, 0)], g(1))
g.__code__ = g.__code__.replace(co_firstlineno=40)
print(lines(g, 0), g(1), sorted({l for *_, l in g.__code__.co_lines()}))
g.__code__ = g.__code__.replace(co_firstlineno=7, co_name="other")
print(lines(g, 0), g(1), g.__code__.co_name)
gen.__code__ = gen.__code__.replace(co_firstlineno=100)
print(next(gen(0)), lines(lambda: list(gen(0)))[1:])


def h(x):
    return 1 / x


def two(x):
    z = 1

    return 1 / x


h.__code__ = h.__code__.replace(co_firstlineno=60)
print(lines(h, 0))
two.__code__ = two.__code__.replace(co_firstlineno=70, co_linetable=bytes(two.__code__.co_linetable))
print(lines(two, 0))
# all on one line: entries without columns, of eight units each
n = len(two.__code__.co_code) // 2
table = b"".join(bytes([0x80 | 13 << 3 | min(8, n - i) - 1, 0]) for i in range(0, n, 8))
two.__code__ = two.__code__.replace(co_linetable=table)
print(lines(two, 0), {l for *_, l in two.__code__.co_lines()})
print(two.__code__.replace(co_firstlineno=70) == two.__code__, h.__code__.replace(co_firstlineno=61) == h.__code__)

print("-- host names")


class Host(str):
    def __len__(self):
        print("  len")
        return super().__len__()

    def encode(self, *a):
        print("  encode", a)
        return super().encode(*a)


for f in socket.gethostbyname, socket.gethostbyname_ex, lambda h: socket.getaddrinfo(h, 80, socket.AF_INET, socket.SOCK_STREAM):
    print(f(Host("127.0.0.1")))
with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
    print(s.bind((Host("127.0.0.1"), 0)))

print("-- tracemalloc")
tracemalloc.start()
x = [[] for _ in range(3000)]
before = tracemalloc.get_traced_memory()[0]
first = tracemalloc.take_snapshot()
print(tracemalloc.get_traced_memory()[0] - before < 5000)
second = tracemalloc.take_snapshot()
print(sum(abs(d.size_diff) for d in second.compare_to(first, "lineno")) < 10000)
y = [bytes(1000) for _ in range(100)]
third = tracemalloc.take_snapshot()
print(max(d.size_diff for d in third.compare_to(second, "lineno")) >= 100000)
tracemalloc.stop()
