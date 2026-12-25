import gc, sys; sys.path.insert(0, sys.argv[1]); import empty
def rss(): return int(next(l for l in open("/proc/self/status") if l.startswith("VmRSS")).split()[1])
k, n, r = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]); m = []
for i in range(r):
    x = empty.fill(k, n); del x
    if i % (r // 12) == 0: gc.collect(); m.append(rss() // 1024)
print(["PyDict_New", "", "", "", "PyList_New"][k], n, "held at once,", r, "rounds, MB:", m, "second half, bytes an object:", round((m[-1] - m[6]) * 1048576 / (n * r * 5 / 12), 2))
