"""empty.py FOLDER KIND: what an object made in C (empty.c) takes while a list holds it, and what is left once it is dropped; three times, in one process a kind."""
import gc, sys; sys.path.insert(0, sys.argv[1]); import empty
def rss(): return int(next(l for l in open("/proc/self/status") if l.startswith("VmRSS")).split()[1])
N, k = 300000, int(sys.argv[2]); a = rss(); out = []
for _ in range(3): x = empty.fill(k, N); b = rss(); del x; gc.collect(); out.append(f"{(b - a) * 1024 // N} held, {(rss() - a) * 1024 // N} dropped")
print(["PyDict_New()", "_PyDict_NewPresized(0)", "_PyDict_NewPresized(1)", "PyDict_New() and one key", "PyList_New(0)"][k] + ", bytes each:", "; ".join(out))
