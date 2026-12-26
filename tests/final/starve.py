"""One thread takes a lock again as soon as it lets it go (it sleeps 2 ms with it); four others want it 100 times in all. How many turns of the first do they need?"""
import threading, time, sys
def go(L, work):
    stop = threading.Event(); turns = 0; got = 0; limit = time.time() + 20
    def drain():
        nonlocal turns
        while not stop.is_set():
            with L: time.sleep(0.002)
            for _ in range(work): pass
            turns += 1
    def want():
        nonlocal got
        for _ in range(25):
            if not L.acquire(timeout=max(0, limit - time.time())): return
            try: time.sleep(0.002); got += 1
            finally: L.release()
    d = threading.Thread(target=drain); w = [threading.Thread(target=want) for _ in range(4)]
    d.start(); [t.start() for t in w]; t0 = time.time(); [t.join() for t in w]; stop.set(); d.join()
    return f"got {got} of 100, turns of the other {turns}, {time.time() - t0:.2f} s"
for name, L in (("Lock", threading.Lock), ("RLock", threading.RLock)):
    for work in (0, 100, 1000, 10000):
        print(f"{name} {work:6}", go(L(), work), flush=True)
