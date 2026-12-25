# The same without C: instances of a class derived from `list`, one in the other, or side by side. deep-python.py on|off deep|flat [N]
import gc, sys, time
if sys.argv[1] == "off": gc.disable()
N = int(sys.argv[3]) if len(sys.argv) > 3 else 2 ** 20
class P(list): pass
t = time.time(); L = None; keep = []
for i in range(N):
    if sys.argv[2] == "deep": L = P((L,)); L.attr = i
    else: L = P((i,)); L.attr = i; keep.append(L)
u = time.time()
m = {l.split(":")[0]: int(l.split()[1]) >> 10 for l in open("/proc/self/status") if l.startswith(("VmPeak", "VmHWM"))}
print(*sys.argv[1:], "make %.1f s" % (u - t), m, "collections", [s["collections"] for s in gc.get_stats()])
