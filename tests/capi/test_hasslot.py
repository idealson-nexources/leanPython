import signal, sys, threading, time, hasslot
from hasslot import Has, Items, Bare, alive, has, number

def show(name, f):
    try: r = f()
    except BaseException as e: r = f"{type(e).__name__}: {e}"
    print(name, r)

class Same(Has): pass
class Own(Has):
    def __contains__(self, x): return "python"
class Up(Has):
    def __contains__(self, x): return not super().__contains__(x)
class Not(Has): __contains__ = None
class Iter(Items):
    def __iter__(self): return iter("ab")
class Raises(Has):
    def __contains__(self, x): raise KeyError(x)

for c in Has, Same, Own, Up, Not, Items, Iter, Bare, Raises:
    print("--", c.__name__)
    for x in 1, 5, 20, "a", None:
        show(repr(x), lambda: x in c(3))
        show("C " + repr(x), lambda: has(c(3), x))
        show("number " + repr(x), lambda: number(c(3), x))
    show("not in", lambda: 1 not in c(3))
    show("direct", lambda: c(3).__contains__(2))

print("-- changed later")
s = Same(3)
print(1 in s, 9 in s)
Same.__contains__ = lambda self, x: x == 9
print(1 in s, 9 in s)
del Same.__contains__
print(1 in s, 9 in s)
s.__contains__ = lambda x: True
print(9 in s)

print("-- objects that end one after the other")
del s
h, most = Has(5), 0
base = alive()
for i in range(1000):
    h.part.part
    most = max(most, alive() - base)
print(most <= 2, alive() - base)

print("-- while signals and other threads ask for attention")
seen = []
signal.signal(signal.SIGALRM, lambda *a: seen.append(1))
# on macOS a signal ends the wait for the GIL (5 ms) before its time: with one each millisecond the main thread never asks for it, with CPython too
pace = 0.02 if sys.platform == "darwin" else 0.001
signal.setitimer(signal.ITIMER_REAL, pace, pace)
stop = False
def work():
    k = Has(4)
    while not stop: k.part
ts = [threading.Thread(target=work) for _ in range(3)]
for t in ts: t.start()
end = time.monotonic() + 30
while len(seen) < 100 and time.monotonic() < end: h.part
signal.setitimer(signal.ITIMER_REAL, 0)
stop = True
for t in ts: t.join()
print(len(seen) >= 100, alive() - base)
for i in range(3):
    signal.raise_signal(signal.SIGALRM)
    n = len(seen)
    h.part
    print(len(seen) == n)
