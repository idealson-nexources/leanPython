# when objects are finalized, and in which order: what a function leaves goes before the caller goes on
import os
import tempfile


class D:
    def __init__(self, n): self.n = n
    def __del__(self): print("del", self.n, end="; ")


def f():
    a = D("a")
    b = D("b")
    c = D("c")
    return 1


print("A", f(), "B")
x = [f(), print("in the list")]
print(f() + f(), "sum")


# a file that its writer did not close
def write(path):
    out = open(path, "w")
    out.write("contents")


with tempfile.TemporaryDirectory() as where:
    import warnings
    warnings.simplefilter("ignore")
    path = os.path.join(where, "file")
    print(repr((write(path), open(path).read())[1]))


# what a finalizer does is seen by the rest of the expression
class Count:
    ended = 0
    def __del__(self): Count.ended += 1


def counted():
    c = Count()
    return 0


print((counted(), Count.ended), (counted(), counted(), Count.ended))


# variables: arguments, others, those that closures share
def args(a, b, *rest, c, **named):
    d = D("d")
    return len(rest)


print(args(D("arg 1"), D("arg 2"), D("rest 1"), D("rest 2"), c=D("c")), "arguments")
print((lambda a, b: a.n + b.n)(D(1), D(2)), "lambda")


def shared():
    first, second, third = D("first"), D("second"), D("third")
    def inner(): return second
    return inner().n


print(shared(), "closure")


def deleted():
    a, b, c = D("a"), D("b"), D("c")
    del b
    a = None
    print("end", end=" ")


deleted()
print()


def last():
    a = D("last")
    del a


print(last(), "last statement")


def kept():
    a, b = D("a"), D("kept")
    return b


print(kept().n, "returned")


# blocks that end with the function
def tried():
    a = D("a")
    try: return D("r").n
    finally: print("finally", end=" ")


print(tried(), "try")


class Manager:
    def __enter__(self): return self
    def __exit__(self, *args): print("exit", end=" ")
    def __del__(self): print("del manager", end="; ")


def managed():
    with Manager() as m: return 5


print(managed(), "with")


def looped():
    for d in [D(i) for i in range(5)]:
        if d.n == 2: return d.n


print(looped(), "for")


def raising():
    a = D("a")
    raise ValueError("raised")


try: raising()
except ValueError as error: print(error, end=" ")
print("exception")


# generators
def generator():
    a, b = D("a"), D("b")
    yield 1
    yield 2


print(list(generator()), "list of a generator")
print(sum(generator()), max(generator()), "sum, max")
for i in generator(): print(i, end=" ")
print("loop")
print([d.n for d in [D(1), D(2)]], [d.n for d in map(D, "xy")], "comprehensions")


def delegating():
    c = D("c")
    yield from generator()
    print("back", end=" ")


print(list(delegating()), "yield from")


# temporaries
print(D(1).n, D(2).n, "attributes")
print(D(1) and D(2) and 3, "and")
print(not D(1), print("then", end=" "), "not")
print(f"{D(1).n}{print('p', end=' ')}", "formatted")
print(sorted([3, 1, 2], key=lambda v: D(v).n), "key")
print(len([D(1), D(2)]), "len")


# containers
def five(): return [D(i) for i in range(5)]


l = five(); l = None; print("list")
l = tuple(five()); l = None; print("tuple")
l = five(); l.clear(); print("list.clear")
l = five(); l[1:3] = []; print("[1:3] = []"); l[:] = []; print("[:] = []")
l = five(); del l[1:4]; print("del [1:4]"); l[:] = [7]; print("[:] = [7]")
l = five(); del l[::2]; print("del [::2]"); del l[:]; print("del [:]")
l = five(); del l[3:0:-1]; print("del [3:0:-1]"); del l[0]; print("del [0]"); l.pop(); print("pop")
l = five(); l[::2] = [1, 2, 3]; print("[::2] ="); l[1] = 0; print("[1] ="); l = None; print()
l = five(); l[4:1:-1] = [1, 2, 3]; print("[4:1:-1] ="); l *= 0; print("*= 0")
d = dict(enumerate(five())); d.clear(); print("dict.clear")
d = dict(enumerate(five())); d.update({1: 1, 3: 3}); print("update"); d.pop(0); print("pop"); d.clear(); print("clear")


# the variables of a function go one after the other
import weakref


class Look(D):
    def __del__(self):
        print("del", self.n, "sees", [w() is not None and w().n for w in self.others], end="; ")


def neighbours():
    a, b, c = Look("a"), Look("b"), Look("c")
    a.others = b.others = c.others = [weakref.ref(v) for v in (a, b, c)]
    return "neighbours"


print(neighbours())


def callback_before(told):
    a = D("a")
    r = weakref.ref(a, lambda r: told.append(r() is None))
    b = D("b")


def callback_after(told):
    r = None
    a = D("a")
    r = weakref.ref(a, lambda r: told.append(r() is None))


for f in callback_before, callback_after:
    told = []
    f(told)
    print(told, f.__name__)


def deep(n):
    a = D(n)
    if n: deep(n - 1)
    b = D(-n)


deep(3); print("deep")
