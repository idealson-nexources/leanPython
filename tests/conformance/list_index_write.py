# xs[i] = v, xs[i] op= v and xs.pop(i): negative and far indexes, two names of one list, bool and __index__, the end of what stood there

def show(f, *args):
    try:
        return repr(f(*args))
    except Exception as e:
        return f"{type(e).__name__}: {e}"


def store(xs, i, v):
    xs[i] = v
    return xs


def pair(xs, ys, v):
    xs[0] = v
    return ys[-1]


def double(xs):
    for i in range(len(xs)):
        xs[i] = xs[i] * 2
    return xs


far = [2**31, 2**62, 2**63 - 1, 2**63, 2**64, -2**62, -2**63, -2**63 - 1, -2**64]
for n in range(4):
    for i in [*range(-5, 5), *far]:
        xs = list(range(n))
        print(n, i, show(store, xs, i, "v"), xs, end="; ")
        xs = list(range(n))
        print(show(xs.pop, i), xs)
    xs = list(range(n))
    print(n, show(xs.pop), xs)

# two names, two lists
a = [1]
print(pair(a, a, 2), a)
b = [1]
c = b[:]
print(pair(b, c, 2), b, c)
rows = [[0]] * 3
rows[-1][0] = 9
rows[1] = [1]
print(rows, rows[0] is rows[2])
a = [1, 2]
a[0] = a
print(a, a[0][0][1])

for ns in [], [1], [3, -4, 2**70], [0.5, "ab", (1,), True]:
    print(double(ns))


# what may be an index
class Index:
    def __init__(self, n, act=lambda: None):
        self.n = n
        self.act = act

    def __index__(self):
        self.act()
        return self.n


class Int(int):
    pass


for i in [True, False, Int(1), Int(-1), Index(1), Index(-2), Index(7), Index(2**64), Index("1"), 1.0, "1", None, (0,)]:
    for f in store, lambda xs, i, v: xs.pop(i):
        xs = [1, 2]
        print(show(f, xs, i, "v"), xs)

# __index__ runs before the length is read
xs = []
print(show(store, xs, Index(0, lambda: xs.append(1)), "v"), xs)
xs = [1, 2]
print(show(store, xs, Index(1, xs.clear), "v"), xs)
xs = []
print(show(xs.pop, Index(0, lambda: xs.append(1))), xs)

# the order: the value, the list, the index
log = []


def say(x, v):
    log.append(x)
    return v


xs = [0, 0]
say("list", xs)[say("index", 1)] = say("value", 5)
say("list", xs)[say("index", 0)] += say("value", 5)
print(log, xs)


# the end of what stood there: after the write, and it sees the list as it is then
class Loud:
    def __init__(self, name, act):
        self.name = name
        self.act = act

    def __del__(self):
        print("end of", self.name, end=": ")
        print(self.act())


xs = [None, None]
xs[0] = Loud("a", lambda: list(xs))
xs[0] = 1
xs[1] = Loud("b", lambda: xs.append(2))
xs[-1] = 3
print(xs)
xs[0] = Loud("c", lambda: xs.clear())
xs[0] = 4
print(xs)


# it writes at the same place
def again():
    xs[0] = "from the end"


xs = [None]
xs[0] = Loud("d", again)
xs[0] = 5
print(xs)

# nothing ends if the index is far; pop gives the object, which ends later
xs = [Loud("e", lambda: list(xs))]
print(show(store, xs, 1, 0))
x = xs.pop()
print("popped", xs)
del x
xs = [Loud("f", lambda: "with its list")]
xs[0] = xs[0]
print("same object")
del xs

# augmented: reads, then writes, by the same index
xs = [1, 2, 3]
xs[-1] += 4
xs[0] *= -1
print(xs, show(lambda: xs.__setitem__(5, 0)), show(lambda: xs.__setitem__(-3, 0)), xs)
