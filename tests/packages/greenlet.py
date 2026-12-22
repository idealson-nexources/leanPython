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
print("ok greenlet")
