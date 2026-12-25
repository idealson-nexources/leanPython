import gc, sys; sys.path.insert(0, sys.argv[1]); import leak
def rss(): return int(next(l for l in open("/proc/self/status") if l.startswith("VmRSS")).split()[1])
N, bad = 40000, 0
for c, box in enumerate(["dict", "list", "tuple", "list (append)", "nothing"]):
    for k, v in enumerate(["list", "tuple", "dict", "set", "bytes", "empty list", "bytearray"]):
        for _ in range(3000): leak.make(c, k)
        gc.collect(); a = rss()
        for _ in range(N): leak.make(c, k)
        gc.collect(); lost = (rss() - a) * 1024 // N
        if lost > 15: bad += 1; print(f"{v} in {box}: {lost} bytes lost each time")
print(bad, "combinations of 35 lose memory")
