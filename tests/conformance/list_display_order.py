# A display evaluates its items from left to right, each in the memory that the one before left, then makes a new list (LeanPython/VM/KernelDisplay.lean)


def note(log, v):
    log.append(v)
    return v


def around(log):
    return [len(log), note(log, 7), len(log), log[-1]]


def spoiled(log):
    return [note(log, 1), log[9], note(log, 2)]


class Loud:
    def __init__(self, log, v):
        self.log, self.v = log, v

    def __del__(self):
        self.log.append(self.v)


def heard(log):
    [Loud(log, 0), 2, Loud(log, 1)]
    return log[:]


log = [5, 6]
print(around(log), log)
log = []
try:
    spoiled(log)
except IndexError as e:
    print(e, log)
print(heard([]))

# the list is new at each evaluation, its items are the very objects
made = [[] for _ in range(5)]
print([a is b for a in made for b in made].count(True))
inner = []
one, two = [inner, inner], [inner, inner]
print(one is two, one == two, one[0] is two[1])
inner.append(1)
one[0] = 3
print(one, two)


# a starred item is unpacked when its turn comes
def grow(log):
    log.append(len(log))
    return log


log = []
print([*grow(log), *grow(log), grow(log), *log])

# the items made before one that raises end with the display
log = []
try:
    [Loud(log, "a"), Loud(log, "b"), 1 // 0]
except ZeroDivisionError:
    log.append("caught")
print(log)
