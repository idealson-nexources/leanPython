import itertools, sys
from send import Plain, Sender, next_, send_, deep

def show(name, f, *a):
    try: r = f(*a)
    except BaseException as e: r = f"{type(e).__name__}: {e.args} {type(e.__context__).__name__}"
    print(name, r)

class Own(StopIteration): pass
class Prop(StopIteration):
    @property
    def value(self): return "property"
class Sub(Plain): pass
class Next(Plain):
    def __next__(self): return "python"
class SubSender(Sender): pass
class NextSender(Sender):
    def __next__(self): return "python"
class Send(Plain):
    def send(self, x): return ("own send", x)

ends = [None, 7, (1, 2), "s", StopIteration(), StopIteration(3), Own(4), Prop(5), ValueError("v"), KeyError("k")]
for c in Plain, Sender, Sub, Next, SubSender, NextSender, Send:
    for how in ends:
        print("--", c.__name__, repr(how))
        for f in next_, lambda o: send_(o, None), lambda o: send_(o, "x"):
            o = c(1, how)
            show("a", f, o); show("b", f, o)
        o = c(2, how)
        show("list", lambda: list(itertools.islice(o, 5))); show("next", next, o, "default")
        def g(): return (yield from c(1, how))
        o = g()
        for i in range(2): show("from", next, o)

def gen():
    x = yield 1
    print("got", x)
    return "value"
g = gen(); show("gen", send_, g, None); show("gen", send_, g, "x"); show("gen", send_, g, None)
g = gen(); show("gen", next_, g); show("gen", next_, g); show("gen", next_, g)
show("not started", send_, gen(), 5)
show("list", next_, iter([1])); show("list", send_, iter([1]), None); show("list", send_, iter([]), None); show("no send", send_, iter([]), 1)
print(sys.exc_info())

words = ["".join(("ab", c)) for c in "cdefghij"]
for n, t in (0, 10), (3, 5000), (40, 300), (200, 20):
    print(n, t, deep(deep, n, t, words), words)
