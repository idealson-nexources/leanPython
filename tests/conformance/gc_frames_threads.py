# Another thread whose variables change while a collection is under way: finalizers run then, and may give it the turn.
import gc, threading, weakref
log, ended, refs = [], [], []
class N:
    def __init__(self, name):
        self.me, self.name = self, name
        refs.append(weakref.ref(self, lambda r: ended.append(name)))
class Plain:
    def __init__(self, name): self.name = name
    def __del__(self): log.append(self.name + " ended")
def collect(what):
    ended.clear(); gc.collect()
    print(what, sorted(ended))
def both(what):
    # what a finalizer lets go is garbage for this collection or for the next one
    ended.clear(); gc.collect(); gc.collect()
    print(what, sorted(ended))

ready, go, done, stop = (threading.Event() for _ in range(4))
class Slow:
    def __init__(self): self.me = self
    def __del__(self):
        log.append("finalizer"); go.set(); done.wait(); log.append("finalizer ends")
def grown():
    many = [[i] for i in range(3000)]
    z = N("of a function called meanwhile"); y = Plain("another plain one")
    log.append(f"thread: {len(many)}")
def work():
    many = [[i] for i in range(6000)]
    x, kept, y = N("x"), N("kept"), Plain("plain")
    ready.set(); go.wait()
    log.append("thread: x goes"); x = None
    log.append("thread: y goes"); y = None  # it ends here, not with the collection
    log.append("thread: a call"); grown()
    x = N("new")
    log.append("thread goes on"); done.set()
    stop.wait(); log.append(f"{x.name} {kept.name} {len(many)}")
t = threading.Thread(target=work); t.start(); ready.wait()
collect("the thread waits"); collect("still")
Slow(); both("it ran during this one")
print(*log, sep="\n"); log.clear()
collect("nothing more")
stop.set(); t.join(); print(*log, sep="\n"); collect("it ended")

# several, which make and drop things all the time
def busy(k):
    rows = [[k, i] for i in range(3000)]
    for turn in range(30):
        a = N(f"{k}"); a.rows = rows; a.last = [a, turn]
        b, a = a, None
        if turn % 10 == k: gc.collect()
        assert b.rows is rows and len(rows) == 3000 and rows[k] == [k, k] and b.last[1] == turn
ts = [threading.Thread(target=busy, args=(k,)) for k in range(4)]
for t in ts: t.start()
for t in ts: t.join()
del ts, t; gc.collect()
print("left:", sum(r() is not None for r in refs))
