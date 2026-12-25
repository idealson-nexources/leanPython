import gc, sys; sys.path.insert(0, sys.argv[1]); import leak
def rss(): return int(next(l for l in open("/proc/self/status") if l.startswith("VmRSS")).split()[1])
if sys.argv[2] == "after":  # as leak.py: the combinations before it come first
    for c, k in [(0, k) for k in range(7)] + [(1, k) for k in range(3)]:
        for _ in range(43000): leak.make(c, k)
for _ in range(3000): leak.make(1, 3)
gc.collect(); m = [rss()]
for _ in range(40):
    for _ in range(100000): leak.make(1, 3)
    gc.collect(); m.append(rss())
print(sys.argv[2], "set in list, 40 times 100,000 turns; KB:", m[0], "then", m[1::3], "bytes a turn, last 2 million:", round((m[-1] - m[20]) * 1024 / 2e6, 3))
