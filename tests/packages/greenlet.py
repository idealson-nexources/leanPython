import gc
import sys
import weakref

import greenlet
from greenlet import getcurrent

main = getcurrent()
g = greenlet.greenlet(lambda x: getcurrent().parent.switch(x + 1) * 2)
assert g.switch(1) == 2 and g.switch(5) == 10 and g.dead


def numbers(n):
    for i in range(n):
        main.switch(i)


# deep stacks, switched in turn
def deep(n, tag):
    if n:
        return deep(n - 1, tag) + 1
    main.switch(tag)
    return 0


gs = [greenlet.greenlet(deep) for _ in range(20)]
assert [x.switch(50, i) for i, x in enumerate(gs)] == list(range(20))
assert [x.switch() for x in gs] == [50] * 20

# exceptions
h = greenlet.greenlet(lambda: 1 / 0)
try:
    h.switch()
except ZeroDivisionError:
    pass
else:
    raise AssertionError
k = greenlet.greenlet(numbers)
assert k.switch(3) == 0
try:
    k.throw(KeyError, "a")
except KeyError as e:
    assert e.args == ("a",)

# a greenlet that nobody holds ends with GreenletExit
seen = []


def wait():
    try:
        main.switch()
    except greenlet.GreenletExit:
        seen.append(1)


w = greenlet.greenlet(wait)
w.switch()
r = weakref.ref(w)
del w
gc.collect()
assert seen == [1] and r() is None

# values that are compared with those of CPython
def tree(n):
    if n:
        yield_(n)
        for k in range(2):
            greenlet.greenlet(tree).switch(n - 1)


order = []
yield_ = order.append
tree(4)
print(order, sum(order))


def fib():
    a, b = 0, 1
    while True:
        got = main.switch(a)
        a, b = b, a + b + (got or 0)


f = greenlet.greenlet(fib)
print([f.switch(*([] if i < 5 or i % 3 else [1.5])) for i in range(12)], bool(f), f.dead, f.parent is main)
events = []
old = greenlet.settrace(lambda e, a: events.append((e, a[0] is main, a[1] is main)))
f.switch()
try:
    f.throw(ValueError("x"))
except ValueError as e:
    print("raised", e)
greenlet.settrace(old)
print(events, f.dead)
import contextvars
var = contextvars.ContextVar("var", default=0)


def ctx(v):
    var.set(v)
    main.switch(var.get())
    return var.get() * 2.5


both = [greenlet.greenlet(ctx) for _ in range(3)]
print([x.switch(i) for i, x in enumerate(both)], [x.switch() for x in both], var.get())
import threading
import time


# one that waits is never collected, cycle or not; one whose thread is over ends without running
class Last:
    def __del__(self):
        ended.append(1)


def cycle():
    def body():
        getcurrent().last = Last()
        main.switch()

    c = greenlet.greenlet(body)
    c.links = [c]
    c.switch()
    return weakref.ref(c)


ended = []
c = cycle()
gc.collect()
print(c() is not None, ended)
c().switch()
gc.collect()
print(c(), ended)


def waits(out, go):
    def body():
        last = Last()
        while True:
            getcurrent().parent.switch()

    x = greenlet.greenlet(body)
    x.switch()
    out.append(x)
    go.wait()


for i in range(20):
    out, go = [], threading.Event()
    threads = [threading.Thread(target=waits, args=(out, go)) for _ in range(8)]
    for t in threads:
        t.start()
    go.set()
    for t in threads:
        t.join()
    if i % 2:
        out.append(out)
    del out, threads, t
    gc.collect()

# greenlets that wait when their thread ends, dropped after: greenlet can only throw their stacks away. In CPython nothing in them is run or ended

ended = []


class Told:
    def __init__(self, name):
        self.name = name

    def __del__(self):
        ended.append(self.name)


def abandoned(arg):
    local = Told("local")
    try:
        sorted([1, 2], key=lambda x: getcurrent().parent.switch(local.name))
    finally:
        ended.append("finally")


def leave(kept, answers):
    for i in range(50):
        kept.append(greenlet.greenlet(abandoned))
        answers.append(kept[-1].switch(Told("argument")))


kept, answers = [], []
t = threading.Thread(target=leave, args=(kept, answers))
t.start()
t.join()
assert answers == ["local"] * 50
# greenlet is told of the end of the thread by its state, which may go a little after `join` returns
limit = time.monotonic() + 20
while not all(x.dead for x in kept) and time.monotonic() < limit:
    time.sleep(0.001)
assert all(x.dead for x in kept)
refs = [weakref.ref(x) for x in kept]
kept.clear()
gc.collect()
assert [x() for x in refs] == [None] * 50 and ended == [], ended
leave(kept, answers)
kept.clear()
gc.collect()
assert sorted(ended) == ["argument"] * 50 + ["finally"] * 50 + ["local"] * 50, ended

print("ok greenlet")
