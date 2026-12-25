"""gc.collect(0) after little work, with many objects alive: what Odoo does at the end of each transaction of its tests (odoo/orm/environments.py)."""
import gc, sys, time
big = [{"id": i, "x": [i, (i, str(i))]} for i in range(int(sys.argv[1]) if len(sys.argv) > 1 else 300000)]
class Node: pass
def work(n):
    for _ in range(n):
        a = Node(); a.me = a
gc.collect(); gc.collect()
for g in (0, 1, 2):
    t = time.perf_counter()
    for _ in range(20): work(100); gc.collect(g)
    print(f"gc.collect({g}): {(time.perf_counter() - t) / 20 * 1000:.2f} ms each")
