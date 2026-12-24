# Weak references made and dropped in a loop, between two collections: what is left of them must not be gone through at each turn
import gc
import time
import weakref


class Thing:
    pass


class Ref(weakref.ref):
    pass


gc.disable()
a = Thing()
d = weakref.WeakKeyDictionary()
d[a] = 1


def turns(n):
    t = time.process_time()
    for _ in range(n):
        d[a]
        weakref.ref(a, print)
        Ref(a)
    return time.process_time() - t


turns(500)
first = min(turns(500) for _ in range(5))
turns(20000)
print("as fast after 20000 turns:", min(turns(500) for _ in range(5)) < 5 * first)
print(weakref.getweakrefcount(a), len(weakref.getweakrefs(a)))

# those that are held stay, in the same order, whatever comes and goes between
told = []
held = []
for i in range(40):
    held.append(weakref.ref(a, lambda r, i=i: told.append(i)))
    for _ in range(i % 5):
        weakref.ref(a, told.append)
        weakref.ref(a)
print(weakref.getweakrefcount(a), weakref.getweakrefs(a)[1:] == held[::-1])
del held[::2]
for _ in range(100):
    weakref.ref(a, told.append)
print(weakref.getweakrefcount(a), len(d))

# a reference that is itself referred to weakly, dropped while its attributes are kept
r = Ref(a, told.append)
r.name = "x"
kept = vars(r)
s = weakref.ref(r, lambda s: told.append("reference gone"))
print(s() is r, s().name)
del r
for _ in range(100):
    weakref.ref(a, told.append)
fill = [[str(i)] for i in range(1000)]
print(s(), kept, told)
del a
print(told[1:], len(d), [h() for h in held] == [None] * 20)
gc.enable()
gc.collect()
print(len(told), weakref.ref(kept.__class__)() is dict)
