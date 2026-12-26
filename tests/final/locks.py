"""Threads that take a lock and let the turn (the GIL) go: time and processor time with 0 (no thread), 1, 2, 4 and 16 threads. Run it with both interpreters."""
import sys, time, threading, os
fd = os.open("/dev/null", 1); l = threading.Lock(); r = threading.RLock()
def run(body, threads, n=20000):
    def f():
        for _ in range(n // max(threads, 1)): body()
    t = time.time(); c = os.times()
    ts = [threading.Thread(target=f) for _ in range(threads)]
    if ts: [x.start() for x in ts]; [x.join() for x in ts]
    else: f()
    d = os.times(); return f"{time.time()-t:.3f}s ({d[0]-c[0]+d[1]-c[1]:.2f} cpu)"
def a(): os.write(fd, b"x")
def b():
    with l: os.write(fd, b"x")
def c():
    with r: os.write(fd, b"x")
def d():
    with l: sum(range(20))
def e():
    if l.acquire(False): os.write(fd, b"x"); l.release()
for n, x in ("write", a), ("lock: write", b), ("rlock: write", c), ("lock: sum", d), ("nonblock: write", e): print(f"{n:16}", *(run(x, k) for k in (0, 1, 2, 4, 16)))
