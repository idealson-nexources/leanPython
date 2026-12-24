# Garbage in cycles takes a bounded place, whatever the number of objects that live and the size of what the cycles hold, and collections go on coming
# at the same pace. `cycles_bounded.py N…`: other numbers of living objects, and what was found.
import gc, sys
from cycles_collected import kinds, Plain

def room():
    "KB, 0 where the system does not tell"
    try:
        with open("/proc/self/statm") as f: return int(f.read().split()[1]) * 4
    except OSError: return 0
class Living: __slots__ = "a", "b"
def living(n):
    out = []
    for i in range(n):
        x = Living(); x.a = [i]; x.b = out[-1:]; out.append(x)
    return out
class State:
    found = garbage = longest = peak = 0
def told(phase, info):
    if phase == "stop": State.found += 1; State.garbage += info["collected"]; State.longest = max(State.longest, info["collected"])
gc.callbacks.append(told)

def run(make, turns, every, what):
    gc.collect(); State.found = State.garbage = State.longest = State.peak = 0
    before = room(); bound = 3 * before + 400_000
    for i in range(turns):
        make(what(i))
        if i % every == 0: State.peak = max(State.peak, room())
    name = getattr(make, "__name__", "?")
    if verbose: print(f"  {name:18} {State.found:5} collections, the longest of {State.longest:8} objects; {before >> 10} MB before, at most {State.peak >> 10}")
    return State.peak <= bound and State.found > 0

verbose = len(sys.argv) > 1
for n in [int(x) for x in sys.argv[1:]] or [0, 60_000]:
    alive = living(n)
    if verbose: print(n, "living")
    names = kinds if verbose else [lambda m: [f(m) for f in kinds]]
    turns = 4 * n + 1_000_000 if verbose else 60_000
    print(n, all([run(f, turns, turns // 200, lambda i: Plain()) for f in names]))
    del alive

# what a cycle holds may be big: 12,000 buffers of 128 KB, one after the other, in the variables of a function that caught its exception
def reader(m):
    buffer = bytearray(b"x") * (1 << 17)
    try: raise ValueError
    except ValueError as e: kept = e
print("big", run(reader, 12000, 50, lambda i: None))
def holder(m): m.buffer = bytearray(b"x") * (1 << 17); m.itself = m
print("big, in instances", run(holder, 12000, 50, lambda i: Plain()))

# memory that no collection can free (that of a library in C, of a mapped file) does not call for one after the other
def small(m): l = [m]; l.append(l)
run(small, 400_000, 100_000, lambda i: None); low = State.found
kept = [bytearray(b"x") * (1 << 18) for i in range(2000)]
run(small, 400_000, 100_000, lambda i: None); print("as many collections beside 500 MB", State.found <= 2 * low + 2)
del kept
# none when the program wants none, whatever the memory
gc.disable(); State.found = 0
for i in range(2000): m = Plain(); m.buffer = bytearray(b"x") * (1 << 18); m.itself = m
for i in range(300_000): small(None)
print("disabled", State.found, room() == 0 or room() > 500_000)
gc.enable(); gc.collect(); print("enabled", State.found > 0)
