def count(n=0):
    while True:
        yield n
        n += 1
g = count()
print(next(g), next(g), next(g))
def echo():
    r = None
    while True:
        r = yield r
        if r == "stop":
            return "done"
e = echo()
next(e)
print(e.send(1), e.send("a"))
try:
    e.send("stop")
except StopIteration as s:
    print("value", s.value)
def noisy():
    print("start")
    try:
        yield 1
        print("middle")
        yield 2
    finally:
        print("cleanup")
for x in noisy():
    print("got", x)
    break
n = noisy()
print(next(n))
n.close()
def inner():
    x = yield 1
    print("inner got", x)
    return 5
def outer():
    v = yield from inner()
    print("inner returned", v)
    yield v * 2
o = outer()
print(next(o))
print(o.send("hey"))
print(list(o))
def catcher():
    while True:
        try:
            yield "ready"
        except ValueError as ex:
            print("caught", ex)
c = catcher()
next(c)
print(c.throw(ValueError("boom")))
print(sum(x * x for x in range(10)))
lazy = (print("eval", i) or i for i in range(3))
print("before")
print(next(lazy))
def primes():
    seen = []
    n = 2
    while True:
        if all(n % p for p in seen):
            seen.append(n)
            yield n
        n += 1
import itertools
print(list(itertools.islice(primes(), 10)))
print(list(zip(count(), "abc")))
print(list(itertools.takewhile(lambda v: v < 5, count())))
def tree(t):
    if t:
        l, v, r = t
        yield from tree(l)
        yield v
        yield from tree(r)
print(list(tree(((None, 1, None), 2, (None, 3, None)))))
def f():
    print((yield 1) + (yield 2))
z = f(); next(z); z.send(10)
try: z.send(20)
except StopIteration: print("end")
