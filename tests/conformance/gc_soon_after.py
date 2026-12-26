# After `gc.collect()` the next collection comes by itself before 10,000 lists are made, however seldom the program was collected before
import gc
import weakref


class Loop:
    def __init__(self):
        self.me = self


def lists():
    """How many lists until a cycle is found."""
    found = []
    c = Loop()
    w = weakref.ref(c, found.append)
    del c
    junk = []
    while not found and len(junk) < 100000:
        junk.append([])
    return len(junk)


gc.collect()
print(lists() <= 10000)
# next to no garbage among many objects: collections come seldom
kept = []
for i in range(6):
    kept = [[] for _ in range(700000)]
del kept
for i in range(3):
    gc.collect()
    print(lists() <= 10000)
