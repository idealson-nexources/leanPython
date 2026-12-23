# A weak reference to a weak reference must not keep it half alive: the values of `d` go together, the object before the reference to it
# (LeanPython) or after (CPython), and the callback of a reference that is gone is not called.
import gc
import weakref


class Thing:
    pass


class Ref(weakref.ref):
    pass


class Closing(weakref.ref):
    def __del__(self):
        self.name


told = []


def drop(cls):
    o = Thing()
    r = cls(o, told.append)
    r.name = "x" * 50
    r.more = [r.name] * 3
    s = weakref.ref(r, lambda s: told.append("reference gone"))
    assert s() is r and s() == r and s().name == r.name and s()() is o
    d = {1: r, 2: o}
    del r, o
    assert s()() is d[2]
    d.clear()
    d = None
    # what the freed memory is used for now
    fill = [{str(i): i} for i in range(50)]
    print(cls.__name__, s(), told)
    told.clear()
    return s


def drop_dict(cls):
    o = Thing()
    r = cls(o, told.append)
    r.name = "x" * 50
    s = weakref.ref(r)
    d = {1: r, 2: o}
    del r, o
    d = None
    fill = [{str(i): i} for i in range(50)]
    print(cls.__name__, s(), told)
    told.clear()


for cls in Ref, Closing:
    for i in range(20):
        drop(cls)
        drop_dict(cls)
    gc.collect()


# `weakref.WeakMethod` is such a reference, and refers to itself weakly
class Speaker:
    def speak(self):
        return "speaks"


def method():
    o = Speaker()
    m = weakref.WeakMethod(o.speak, lambda m: told.append(m() is None))
    assert m()() == "speaks"
    d = {1: m, 2: o}
    del m, o
    d = None
    print("WeakMethod", told)


for i in range(20):
    method()
