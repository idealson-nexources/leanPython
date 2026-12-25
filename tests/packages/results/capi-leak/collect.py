"""collect.py FOLDER ROUNDS EVERY: 300,000 dicts made in C (empty.c), dropped, ROUNDS times; gc.collect() after each EVERY rounds (0: never). The memory after each twelfth of it."""
import gc, sys; sys.path.insert(0, sys.argv[1]); import empty
def rss(): return int(next(l for l in open("/proc/self/status") if l.startswith("VmRSS")).split()[1]) // 1024
rounds, every, m = int(sys.argv[2]), int(sys.argv[3]), []
for i in range(rounds):
    x = empty.fill(0, 300000); del x
    if every and i % every == 0: gc.collect()
    if i % (rounds // 12) == 0: m.append(rss())
print(rounds, "rounds, gc.collect()", f"every {every}" if every else "never", "MB:", m)
