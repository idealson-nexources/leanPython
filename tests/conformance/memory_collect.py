# A collection when the system refuses memory (RLIMIT_AS), from nothing left to more than enough: it finds all the garbage, or raises MemoryError and
# leaves everything as it was, so that the next one finds it. Each limit is tried in a child.
import gc
import os
import resource
import weakref

MB = 1 << 20
KIND = resource.RLIMIT_AS
FREE = resource.getrlimit(KIND)


def limit(more):
    with open("/proc/self/statm") as f:
        now = int(f.read().split()[0]) * resource.getpagesize()
    resource.setrlimit(KIND, (now + more, FREE[1]))


def child(f, more):
    pid = os.fork()
    if pid:
        return os.waitstatus_to_exitcode(os.waitpid(pid, 0)[1])
    code = 13
    try:
        limit(more)
        code = f()
    except MemoryError:
        code = 14
    finally:
        os._exit(code)


def collects():
    """10: all found at once; 11: MemoryError, then all found; 12: another number."""
    try:
        n = gc.collect()
    except MemoryError:
        resource.setrlimit(KIND, FREE)
        return 11 if gc.collect() == GARBAGE and check() else 12
    return 10 if n == GARBAGE and check() else 12


def check():
    resource.setrlimit(KIND, FREE)
    return gc.collect() == 0 and sum(x[0] for x in kept) == total and all(r() is None for r in refs)


def sweep(name, f=collects, steps=range(0, 160, 10), ends={10, 11}):
    codes = [child(f, more * MB) for more in steps]
    print(name, "never another end:", set(codes) <= ends, "enough at last:", codes[-1] == 10)


class Node:
    pass


class Final:
    def __del__(self):
        ended.append(1)


gc.disable()
ended = []
refs = []
kept = [[i] for i in range(300_000)]
total = sum(x[0] for x in kept)
GARBAGE = 1000


def garbage(cls=Node):
    for i in range(GARBAGE):
        x = cls()
        x.me = x
        refs.append(weakref.ref(x))


gc.collect()
garbage()
sweep("first collection")
gc.collect()
gc.collect()
# most is known from the collections before, and some of it has changed
for i in range(0, 300_000, 7):
    kept[i] = [i]
refs.clear()
garbage()
sweep("after a change")
gc.collect()
refs.clear()
garbage(Final)
sweep("finalizers")
gc.collect()
print(len(ended))


def crowded():
    """Garbage made once the allocator gets no big piece of memory any more."""
    made = 0
    try:
        for i in range(300_000):
            x = Node()
            x.me = x
            made += 1
    except MemoryError:
        pass
    x = None
    resource.setrlimit(KIND, FREE)
    return 10 if made > 50_000 and abs(gc.collect() - made) < 3 and gc.collect() == 0 else 12


gc.collect()
sweep("when memory comes in small pieces", crowded, range(25, 200, 50))


def automatic():
    gc.enable()
    for i in range(300_000):
        x = Node()
        x.me = x
    return 10


gc.collect()
sweep("not asked for", automatic, range(20, 160, 40), {10, 14})
