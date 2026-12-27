# greenlet-abandoned.py: bytes kept by each greenlet that waited in a thread and was dropped after its end, for several functions. CPython keeps something too, but for the smallest.
import gc, sys, threading, greenlet
from operator import call
def rss():
    gc.collect(); return int(next(l for l in open("/proc/self/smaps_rollup") if l.startswith("Private_Dirty")).split()[1])
def wait(): greenlet.getcurrent().parent.switch()
def two(): wait()
def nine(n=8): wait() if n == 0 else nine(n - 1)
def loc(): a = b = c = d = e = f = g = h = 1; greenlet.getcurrent().parent.switch()
def lst(): a = [1, 2]; greenlet.getcurrent().parent.switch()
def direct(): greenlet.getcurrent().parent.switch()
def parentless(p): p.switch()
def viamap(): list(map(lambda _: wait(), [1]))
def tr():
    try: wait()
    except greenlet.GreenletExit: raise
def nof(): return None
N = 2000
def fill(l, how):
    main = greenlet.getcurrent()
    for _ in range(N):
        if how == "native": g = greenlet.greenlet(main.switch)
        elif how == "partial": g = greenlet.greenlet(call)
        elif how == "started_done": g = greenlet.greenlet(nof)
        else: g = greenlet.greenlet(globals()[how])
        l.append(g)
        if how == "partial": g.switch(main.switch)
        elif how == "parentless": g.switch(main)
        else: g.switch()
for how in "started_done", "native", "partial", "wait", "direct", "parentless", "two", "nine", "loc", "lst", "tr", "viamap":
    m = []
    for _ in range(14):
        l = []; t = threading.Thread(target=fill, args=(l, how)); t.start(); t.join(); del t; l.clear(); m.append(rss())
    print(how, round((m[-1] - m[5]) * 1024 / 8 / N), flush=True)
