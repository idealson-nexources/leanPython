# `threading.local`: each thread has a dict of its own, which the object holds. Another thread may run at any moment, also during an `__init__`
# that is called for a new thread, or while one holds its `__dict__`.
import gc, os, threading, time, weakref

def run(f, *args):
    ts = [threading.Thread(target=f, args=(i, *args)) for i in range(6)]
    for t in ts: t.start()
    for t in ts: t.join()

class Slow(threading.local):
    made = 0
    def __init__(self, n):
        self.n, self.mine = n, threading.get_ident()
        time.sleep(0.002)
        self.late = threading.get_ident()
        time.sleep(0.002)

bad = []
def attributes(i, l):
    l.x = i
    for _ in range(10):
        time.sleep(0.0003)
        got = l.x, l.n, l.mine, l.late
        if got != (i, 7, threading.get_ident(), threading.get_ident()): bad.append(got)
for _ in range(5): run(attributes, Slow(7))
print("attributes", bad)

gate = threading.Barrier(6)
def dicts(i, l, out):
    d = l.__dict__
    d["y"] = i
    gate.wait()
    l.z = i
    gate.wait()
    out.append((i, sorted(d.items()), d is l.__dict__, sorted(vars(l)), l.y))
out = []
l = threading.local(); l.y = "main"
run(dicts, l, out)
print(*sorted(out), sep="\n")
print(l.__dict__)

# an error in `__init__`: it is called again by the next use
class Once(threading.local):
    calls = 0
    def __init__(self, *a):
        Once.calls += 1
        self.left = a
        if Once.calls == 2: raise ValueError(Once.calls)
l = Once(1, 2)
def again():
    for _ in range(3):
        try: print(l.left, l.__dict__)
        except ValueError as e: print("error", e)
t = threading.Thread(target=again); t.start(); t.join()
print(Once.calls, l.left)

# what is in `__slots__` belongs to all threads
class Slots(threading.local):
    __slots__ = ("common",)
l = Slots(); l.common = 1; l.own = 1
def slots(): print(l.common, hasattr(l, "own")); l.common = 2; l.own = 3
t = threading.Thread(target=slots); t.start(); t.join()
print(l.common, l.own)

# what a thread leaves goes with it, or with the object
class Value:
    def __init__(self, name): self.name = name
    def __del__(self): print("end of", self.name)
l = threading.local(); l.v = Value("main")
def leave(name, *wait): l.v = Value(name); [w.wait() for w in wait]
t = threading.Thread(target=leave, args=("thread",)); t.start(); t.join()
print("the thread ended")
ready, go = threading.Barrier(2), threading.Event()
def hold():
    k = threading.local(); k.v = Value("held"); k.me = k
    held.append(weakref.ref(k)); ready.wait(); go.wait()
    keep = k.__dict__; del k; gc.collect(); print("dict kept", sorted(keep) == ["me", "v"]); keep.clear()
held = []
t = threading.Thread(target=hold); t.start(); ready.wait(); go.set(); t.join()
gc.collect()
print(held[0]())
def cycle():
    k = threading.local()
    def other(): k.me = k; k.v = Value("cycle"); ready.wait(); go.wait()
    go.clear(); t = threading.Thread(target=other); t.start(); ready.wait()
    k.me = k
    held[0] = weakref.ref(k); go.set(); t.join()
cycle(); gc.collect()
print(held[0]())

# the child of a fork has one thread: what the others had is gone, and a new thread, which may have the number of one of them, begins with nothing
l = threading.local(); l.v = "main"
stop = threading.Event()
def stay(b): l.v = "other"; b.wait(); stop.wait()
b = threading.Barrier(6)
ts = [threading.Thread(target=stay, args=(b,)) for _ in range(5)]
for t in ts: t.start()
b.wait()
import warnings; warnings.simplefilter("ignore")
print(end="", flush=True)
if (pid := os.fork()) == 0:
    seen = []
    new = [threading.Thread(target=lambda: (seen.append(l.__dict__.copy()), time.sleep(0.01))) for _ in range(5)]
    for t in new: t.start()
    for t in new: t.join()
    print("child", l.v, seen, flush=True)
    os._exit(0)
os.waitpid(pid, 0)
stop.set()
for t in ts: t.join()
print("parent", l.v)
