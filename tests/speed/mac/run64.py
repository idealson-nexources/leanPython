import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from use import use
path, out = sys.argv[1], sys.argv[2]
src = open(path).read()
a = src.index("def T(n,f,k=1):"); b = src.index("import json,pickle", a)
import gc
def T(n, f, k=1):
    f(); r = []
    for _ in range(5):
        gc.collect(); x = use(); f(); y = use(); r.append((y[0] - x[0], y[1] - x[1]))
    z = []
    for _ in range(5): x = use(); y = use(); z.append((y[0] - x[0], y[1] - x[1]))
    i0, c0 = min(z); r.sort()
    print(n, r[0][0] - i0, min(c for _, c in r) - c0, sep="\t", file=O, flush=True)
O = open(out, "w"); sys.argv = [path]
g = {"__name__": "__main__", "T": T}
exec(compile(src[:a] + src[b:], path, "exec"), g)
