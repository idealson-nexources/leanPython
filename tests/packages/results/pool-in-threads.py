"""d8b80c6: Segmentation fault, 3 runs of 25 (`pool-in-threads.py x 60`); CPython 3.12.13: 0 of 25. Found by short.py, uvloop and asyncio."""
import concurrent.futures as cf, sys, threading
# threads that live a few milliseconds, 8 at a time, each with a pool of its own
def f():
    with cf.ThreadPoolExecutor(2) as p: assert p.submit(len, "abc").result() == 3
for _ in range(int(sys.argv[2])):
    ts = [threading.Thread(target=f) for _ in range(8)]
    for t in ts: t.start()
    for t in ts: t.join()
