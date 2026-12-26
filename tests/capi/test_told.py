# Objects that C code saw end; others come to their places, and C code is told of their end: at the address that it knows.
import gc

import told


class C: pass


class Ends:
    def __del__(self): pass


def cycle():
    def inner(): pass
    inner.me = inner
    return inner


def plain():
    def inner(): pass
    return inner


def loop():
    d = {}
    d["me"] = d
    return d


source = compile("def f(): return 1", "x", "exec")
kinds = {"function in a cycle": cycle, "function": plain, "code": lambda: source.replace(co_name="q"), "dict in a cycle": loop, "dict": lambda: {1: 2}}
gc.disable()
told.start()
# so many that the blocks of those that end stay for a while
many = [C() for _ in range(4000)]
for x in many: told.touch(x)
gc.collect()
for name, make in kinds.items():
    for finalizer in False, True:
        for gen in 0, 2:
            n = 0
            for _ in range(20):
                l = [C() for _ in range(60)]
                for x in l: told.touch(x)
                x = None; del l
                told.missing()
                l = [make() for _ in range(60)]
                for x in l: told.know(x)
                if finalizer:
                    # with one, the collector tells of all that it found before it clears anything
                    e = Ends(); e.me = e; del e
                x = None; del l; gc.collect(gen)
                n += told.missing()
            print(name, "with a finalizer" if finalizer else "alone", gen, "not told of:", n)
told.stop()
