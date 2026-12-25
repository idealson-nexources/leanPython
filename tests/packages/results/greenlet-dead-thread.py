# greenlet-dead-thread.py HOW [N]: memory (KB) after each of 24 rounds: a thread leaves N (2000) greenlets that were started and wait.
# after: they are dropped when the thread has ended; inside: the thread drops them itself; collect: as after, and gc.collect(); main: no thread at all; unstarted: greenlets that never ran, dropped after.
import gc, sys, threading, greenlet
how, N = sys.argv[1], int((sys.argv + [2000])[2])
def rss(): return int(next(l for l in open("/proc/self/status") if l.startswith("VmRSS")).split()[1])
def wait(): greenlet.getcurrent().parent.switch()
def fill(l):
    for _ in range(N):
        g = greenlet.greenlet(wait); l.append(g)
        if how != "unstarted": g.switch()
    if how == "inside": l.clear()
m = []
for _ in range(24):
    l = []
    if how == "main": fill(l)
    else: t = threading.Thread(target=fill, args=(l,)); t.start(); t.join(); del t
    l.clear()
    if how == "collect": gc.collect()
    m.append(rss())
print(how, m, round((m[-1] - m[11]) * 1024 / 12 / N), "bytes a greenlet in the second half")
