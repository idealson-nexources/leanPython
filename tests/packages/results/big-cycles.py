# big-cycles.py KB TURNS [bytes|bytearray|small]: cycles that hold KB each, no gc.collect(): memory at the start, the most, and how often the collector ran.
# small: the cycle is one list and its content alone is big; else each turn also makes 20 small lists that die at once, as a usual program does.
import gc, sys, time
kb, turns, kind = int(sys.argv[1]), int(sys.argv[2]), (sys.argv + ["bytes"])[3]; ran = [0]
def rss(): return int(next(l for l in open("/proc/self/status") if l.startswith("VmRSS")).split()[1]) // 1024
before, after = [], []
def heard(phase, info):
    if phase == "start": ran[0] += 1; before.append(rss())
    else: after.append(rss())
gc.callbacks.append(heard); first = most = rss(); t = time.time(); last = 0
for i in range(turns):
    a = [b"x" * (kb * 1024) if kind != "bytearray" else bytearray(b"x") * (kb * 1024)]; a.append(a); del a
    if kind != "small":
        for _ in range(20): [i]
    if i % (1 if kb >= 1000 else 10) == 0:
        most = max(most, rss())
        if most > 6000: print("STOPPED at 6 GB,", end=" "); break
print(f"{kb} KB, {i + 1} turns, {kind}: {first} MB at the start, {most} at most (bound 2 x + 256: {2 * first + 256}), {ran[0]} collections, {time.time() - t:.1f} s")
worst = max(((b, 2 * a + 256) for a, b in zip([first] + after, before)), key=lambda x: x[0] - x[1], default=None)
print("   before each collection", before[:7], "after", after[:7], "; farthest over its bound (MB, bound):", worst)
