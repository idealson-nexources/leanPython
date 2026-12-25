import gc, sys; sys.path.insert(0, sys.argv[1]); import empty
def rss(): return int(next(l for l in open("/proc/self/status") if l.startswith("VmRSS")).split()[1])
kind, n, r, once = sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
make = {"cdict": lambda: empty.fill(0, n), "clist": lambda: empty.fill(4, n), "pydict": lambda: [{} for _ in range(n)], "pylist": lambda: [[] for _ in range(n)], "nothing": lambda: None}[kind]
if once == "first": empty.fill(0, n)
m = []
for i in range(r):
    if once != "idle" or i == 0: x = make(); del x
    gc.collect()
    if i % (r // 8) == 0: m.append(rss() // 1024)
print(kind, n, once, r, "collections, MB:", m, "bytes each collection, second half:", (m[-1] - m[4]) * 1048576 // (r * 3 // 8))
