# A finalizer run by the collector drops the last reference to other garbage: that garbage
# is finalized too, by a later collection, and never freed without it.
import gc
import threading
import weakref

gc.disable()
held = {}


class First:
    def __init__(self):
        self.me = self

    def __del__(self):
        print("first finalized")
        held.clear()


class Second:
    def __init__(self):
        self.me = self

    def __del__(self):
        print("second finalized", self.me is self)


First()
second = Second()
held["second"] = second
ref = weakref.ref(second)
del second
gc.collect()
print("collected once", ref() is not None)
gc.collect()
print("collected twice", ref() is not None)


# the same with thread-local data, whose finalizer is in the interpreter
class Local(threading.local):
    def __init__(self):
        self.me = self


def churn():
    return len([{i: [i]} for i in range(20000)])


for _ in range(5):
    First()
    held["local"] = Local()
    gc.collect()
    gc.collect()
    for _ in range(3):
        t = threading.Thread(target=churn)
        t.start()
        t.join()
print("done")


# a finalizer of a subclass that does not call the one of threading.local
class Quiet(threading.local):
    def __del__(self):
        print("quiet finalized")


for _ in range(2):
    q = Quiet()
    q.x = [1]
    del q
    churn()
    t = threading.Thread(target=churn)
    t.start()
    t.join()
print("end")


# a cycle that holds a suspended generator: its `finally` runs
class Holder:
    pass


def gen(h):
    try:
        yield h
    finally:
        print("generator closed", h.name)


h = Holder()
h.name = "h"
h.gen = gen(h)
next(h.gen)
held["holder"] = h
del h
First()
gc.collect()
print("generator: collected once")
gc.collect()
print("generator: collected twice")
