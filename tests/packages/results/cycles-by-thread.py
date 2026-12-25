# cycles-by-thread.py EACH: 20,000 cycles of 10 KB, EACH by one thread (0: all by the main one), no gc.collect(). Memory (KB) after each tenth, and how often the collector ran.
import gc, sys, threading
each = int(sys.argv[1]); ran = [0]
gc.callbacks.append(lambda phase, info: phase == "start" and ran.__setitem__(0, ran[0] + 1))
def rss(): return int(next(l for l in open("/proc/self/status") if l.startswith("VmRSS")).split()[1])
def some(n):
    for _ in range(n): a = [bytearray(10000)]; a.append(a)
m = [rss()]
for _ in range(10):
    if not each: some(2000)
    else:
        for _ in range(2000 // each): t = threading.Thread(target=some, args=(each,)); t.start(); t.join()
    m.append(rss())
print("by the main thread" if not each else f"{each} by a thread", m, "collections", ran[0])
