import array, datetime, gc, sys, tempfile, threading, time, weakref
import system
from system import Node

def t(name, f, *a):
    try: print(name, "->", f(*a))
    except BaseException as e: print(name, "!", type(e).__name__, e)

t("memory", system.memory)
# objects freed at once, through C and Python containers
n = Node(); n.link = [n.exports, "x"]
print(system.count(), n.link); del n; print(system.count())
# cycles
def cycle(kind):
    n = Node()
    if kind == "self": n.link = n
    elif kind == "list": n.link = [n]
    elif kind == "dict": n.link = {"a": (1, {2: n})}
    elif kind == "object":
        class C: pass
        c = C(); c.n = n; n.link = c
    elif kind == "chain":
        first = n
        for _ in range(100): m = Node(); m.link = n; n = m
        first.link = n
    elif kind == "method": n.link = [n].append
    return weakref.ref(n)
for k in "self", "list", "dict", "object", "chain":
    r = cycle(k)
    before = system.count(), r() is None
    gc.collect(); print(k, before, system.count(), r() is None)
# what is held stays
n = Node(); n.link = [n]; keep = n.link; del n
gc.collect(); print(system.count(), keep[0].link is keep)
seen = []
w = weakref.ref(keep[0], lambda r: seen.append(r() is None))
keep.clear(); gc.collect(); print(system.count(), seen, w() is None)

got = []
print(system.run_thread(lambda *a: got.append((a, threading.current_thread() is threading.main_thread()))), got)
t("pending", system.pending, lambda: print("called"))
for i in range(1000): pass
time.sleep(0.01)
t("capsule", system.capsule)
class P: pass
p = P(); r, ok, same = system.weak(p)
print(r() is p, ok, same); del p; print(r())
t("weak", system.weak, 5)
n = Node(); r, ok, same = system.weak(n); print(r() is n, ok, same, weakref.getweakrefcount(n)); del n; print(r())

for o in b"bytes", bytearray(b"array"), array.array("i", [1, 2, 3]), memoryview(b"abcdef")[::2], memoryview(bytes(range(6))).cast("B", (2, 3)), Node():
    t("buffer", system.buffer, o)
t("buffer", system.buffer, "text"); t("buffer", system.buffer, 5)
t("buffer", system.buffer, b"ro", 1); t("buffer", system.buffer, bytearray(b"simple"), 0)
b = bytearray(b"abcdef")
def change(): b[1] = 65; return bytes(b)
print(system.poke(b, change), b)
def grow(): b.append(1)
t("grow", system.poke, b, grow)
n = Node(); m = memoryview(n); print(n.exports, bytes(m), m.readonly, m.format, m.shape); m[0] = 90; m.release(); print(n.exports, bytes(n))
v = system.view(); v[0] = 77; print(bytes(system.view()), type(v).__name__)

for d in None, datetime.date(1, 2, 3), datetime.datetime(2020, 12, 31, 23, 59, 58, 999999), datetime.datetime(1, 1, 1, tzinfo=datetime.timezone.utc), \
         datetime.time(1, 2, 3, 4), datetime.timedelta(-1, 5, 6), 3:
    t("dates", system.dates, d)
with tempfile.TemporaryFile("w+") as f:
    print(system.files(f, "a/path")); f.seek(0); print(f.read())
t("files", system.files, 5.5, "")
t("numbers", system.numbers); t("context", system.context)
g = {"a": 20, "__builtins__": {}}
t("run", system.run, g); sys.stderr.flush()
events = []
sys.addaudithook(lambda e, a: events.append((e, a)) if e == "system.event" else None)
t("sys", system.sysobj); print(events)
