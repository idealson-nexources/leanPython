# A function given as an argument: called, let go of, held by nobody else; and `pop` from a call.
class Loud:
    def __init__(self, name, seen):
        self.name = name
        self.seen = seen
    def __del__(self):
        self.seen.append(self.name)

seen = []

def apply(xs, i, f):
    xs[i] = f(xs[i])
    return xs

def forget(f):
    f = None
    return seen[:]

print(apply([1, 2, 3], -1, lambda v: v * 2))
for i in (0, 1, -1, 3):
    xs = [1, 2, 3]
    try:
        print(apply(xs, i, lambda v: xs.append(v)), xs)
    except IndexError as e:
        print(e, xs)
xs = [1, 2]
print(apply(xs, -1, lambda v: xs.append(v) or -v))
xs = [1, 2, 3]
try:
    apply(xs, -1, lambda v: xs.clear())
except IndexError as e:
    print(e, xs)

# kept by a name of the module: letting go of the variable ends nothing
def kept(v, x=Loud("kept", seen)):
    return v
print(forget(kept))
# held by the variable alone: its default, what it captures and its attributes end with it, before the next statement
print(forget(lambda v, x=Loud("default", seen): v))
def closed(o):
    return lambda v: o
print(forget(closed(Loud("captured", seen))))
def attributes():
    def f(v): return v
    f.x = Loud("attribute", seen)
    return f
print(forget(attributes()))
held = [attributes()]
print(forget(held[0]))
print(forget(held.pop()))
del kept
print(seen)

def last(xs):
    return xs.pop()
def take(xs, i):
    return xs.pop(i)
for xs in [], [1], [1, 2, 3]:
    try:
        print(last(xs), xs)
    except IndexError as e:
        print(repr(e), xs)
for i in 0, 1, -1, -3, 2, 3, -4, True, 2 ** 63 - 1, -2 ** 63, 2 ** 63, "0":
    xs = [1, 2, 3]
    try:
        print(i, take(xs, i), xs)
    except Exception as e:
        print(i, repr(e), xs)
