# The variables of a generator, which runs and then waits: known to be alive while it runs, they are so by the generator alone afterwards.
import gc, weakref
class N: pass
ended = []
refs = []
def node(name, next=None):
    n = N(); n.me, n.next, n.name = n, next, name
    refs.append(weakref.ref(n, lambda r: ended.append(name)))
    return n
def collect(what):
    ended.clear(); gc.collect()
    print(what, sorted(ended))

def gen():
    many = [[i] for i in range(6000)]
    x = node("a", node("b", node("c")))
    gc.collect(); collect("it runs")
    yield x.name
    collect("it runs again"); x = x.next
    yield x.name
    x = x.next; collect("on its way")
    yield x.name, len(many)
def use():
    g = gen()
    print(next(g)); collect("it waits"); collect("still")
    print(next(g)); collect("a step on, seen while it waits")
    print(next(g)); collect("nothing changed"); print(g.gi_frame.f_locals["x"].name)
    del g; collect("gone")
use()

def own():
    me = yield
    many = [[i] for i in range(6000)]
    x = node("of a generator that holds itself")
    gc.collect(); collect("it holds itself")
    try: yield
    finally: print("closed", len(many), x.name)
g = own(); next(g); g.send(g); collect("it waits"); del g
collect("its end"); collect("after its end")

def inner():
    many = [[i] for i in range(6000)]
    x = node("inner")
    while (yield len(many)): collect("inner runs")
def outer():
    y = node("outer")
    collect("outer runs")
    yield from inner()
    collect("inner has ended")
    yield 0
g = outer(); print(next(g)); collect("both wait"); print(g.send(True)); collect("both wait again")
print(g.send(False)); collect("outer waits"); del g; collect("nothing left")

async def task(turns):
    many = [[i] for i in range(6000)]
    x = node("of a coroutine", node("next"))
    for i in range(turns):
        gc.collect(); collect("await")
        await Wait()
        x = x.next
    return len(many)
class Wait:
    def __await__(self): yield self
c = task(2)
print(type(c.send(None)).__name__); collect("between")
print(type(c.send(None)).__name__); collect("between")
try: c.send(None)
except StopIteration as e: print(e.value)
collect("the end")
