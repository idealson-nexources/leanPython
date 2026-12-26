# The line of a statement of several lines that made each object.
import tracemalloc, sys
def lines(): return sorted(x.traceback[0].lineno for x in tracemalloc.take_snapshot().filter_traces([tracemalloc.Filter(True, __file__)]).traces if x.size > 90000)
n = 100000
tracemalloc.start()
a = [
    b"x" * n,
]
print(lines()); del a
a = [
    b"x" * n,
    b"y" * n,
    [1] * n
]
print(lines()); del a
a = {
    "k": b"x" * n,
    "l":
        b"y" * n,
}
print(lines()); del a
def f(*a, **k): return a, k
a = f(
    b"x" * n,
    k=b"y" * n,
)
print(lines()); del a
a = (b"x" * n
     + b"y" * n
     + b"z" * n)
print(lines()); del a
a = f(1,
      bytes(n), [bytearray(n),
                 "é" * n])
print(lines()); del a
a = (1 if n else
     2,
     b"x" * n if n else
     3)
print(lines()); del a
a = [
    b"%d" % i * n
    for i in range(3)
]
print(lines()); del a
x = \
    b"x" * n
print(lines()); del x
