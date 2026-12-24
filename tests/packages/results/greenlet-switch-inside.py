# greenlet-switch-inside.py NAME: memory (KB) while a greenlet switches in and out, again and again, from inside a function of the interpreter that called Python back.
# direct: from Python code alone; readline: from readinto(), called by BufferedReader.readline(); buffered: the same, the greenlet reads and the main one gives; sort, map: from the function that they were given.
# Reduced further by another session (not run here): what matters is a new memoryview held while the greenlets switch, not the reader.
# both, bothsort: the two sides switch from inside; bothsize N: with buffers of N bytes.
import sys, gc, io, os, time, greenlet
main = greenlet.getcurrent()
class Raw(io.RawIOBase):
    def readable(self): return True
    def readinto(self, b): self.there.switch(); b[:4] = b"abc\n"; return 4
def idle():
    while 1: main.switch()
def reader():
    r = Raw(); r.there = main; f = io.BufferedReader(r)
    while 1: f.readline()
def sorter():
    while 1: sorted([1], key=lambda x: main.switch() or 0)
def mapper():
    while 1: list(map(lambda x: main.switch(), [1]))
def python():
    def f(): main.switch()
    while 1: f()
def small():
    r = Raw(); r.there = main; f = io.BufferedReader(r, SIZE)
    while 1: f.readline()
name = sys.argv[1]; SIZE = int((sys.argv + [8192])[2]) if name == 'bothsize' else 0; g = greenlet.greenlet({"direct": python, "readline": idle, "buffered": reader, "both": reader, "bothsort": sorter, "bothsize": small, "sort": sorter, "map": mapper}[name]); g.switch()
once = g.switch
if name in ("readline", "both"): raw = Raw(); raw.there = g; once = io.BufferedReader(raw).readline
if name == "bothsort": once = lambda: sorted([1], key=lambda x: g.switch() or 0)
if name == "bothsize": raw = Raw(); raw.there = g; once = io.BufferedReader(raw, SIZE).readline
def rss(): return int(next(l for l in open("/proc/self/status") if l.startswith("VmRSS")).split()[1])
t = time.time(); n = 0; m = []
while time.time() - t < 3: once(); n += 1
for _ in range(7):
    gc.collect(); m.append(rss())
    for _ in range(n): once()
gc.collect(); m.append(rss()); print(f"{' '.join(sys.argv[1:]):15} {n * 7:9} turns {(m[-1] - m[0]) * 1024 / n / 7:7.1f} bytes each {m}", flush=True); os._exit(0)
