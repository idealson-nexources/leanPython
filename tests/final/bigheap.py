"""How long `gc.collect()` takes when a list holds N lists, and one more is added before each collection: bigheap.py [N]. On de79f57 the second collection
does not end from 2**24 lists or so (17,000,000: more than 100 s; CPython 1.3 s). About 2 GB of memory."""
import gc, sys, time
n = int(sys.argv[1]) if len(sys.argv) > 1 else 17_000_000
x = [[] for _ in range(n)]
for _ in range(4):
    x.append([]); t = time.perf_counter(); gc.collect(); print(f"{time.perf_counter() - t:.2f} s", flush=True)
