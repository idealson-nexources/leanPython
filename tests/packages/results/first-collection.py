# first-collection.py SMALL TURNS: cycles of 10 KB and SMALL small lists each turn; at each collection: turn, memory (MB), cycles found. With 20 or 50 the first one finds all its cycles, yet the memory stays.
import gc, sys
def rss(): return int(next(l for l in open("/proc/self/status") if l.startswith("VmRSS")).split()[1]) // 1024
log = []; i = 0
gc.callbacks.append(lambda p, d: log.append((p, i, rss(), d.get("collected"))))
small = int(sys.argv[1])
for i in range(int(sys.argv[2])):
    a = [b"x" * 10240]; a.append(a); del a
    for _ in range(small): [i]
    if log and len(log) == 2 and len(sys.argv) > 3 and i == log[1][1] + 1: log.append(("next turn", i, rss()))
print(small, log[:7])
