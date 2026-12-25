# Programs that are not among the 64 and do not count for their mean: what a long-running server does, which short programs do not show. Same output as programs.py, and the
# same rule: do not change one, add another. compare.py runs them after the 64, and shows them apart.
import gc, os, sys

def T(name, f):
    f(); gc.collect(); r = []
    for g in (lambda: None), f:
        sys.stdout.flush()
        p = os.fork()
        if not p: g(); os._exit(0)
        os.waitpid(p, 0); r.append(p)
    print(name, *r, flush=True)

class Response: pass
class JsonResponse: pass
def build(n): return [{"id": i, "x": [i, (i, str(i))]} for i in range(n)]
def install():
    # a collection sees more than the server will ever have again, all of it held by a function
    work = build(120000); gc.collect(); return work[:60000]
registry = install(); holder = [[[registry]]]

def requests():
    # a big heap that does not change; each request gives another class to an object, and wants its own cycles gone, as Odoo does
    for i in range(40):
        r = Response(); r.me = r; r.__class__ = JsonResponse
        del r; gc.collect(0)
def reload():
    # the shortest path to the heap goes, and there is another one
    global registry
    registry = None
    for i in range(40): gc.collect(0)
    registry = holder[0][0][0]

for name, f in ("gc.requests", requests), ("gc.reload", reload):
    if name in sys.argv[1:] or not sys.argv[1:]: T(name, f)
