import collections
class R:
    def __init__(s, u): s.u = u
    def __hash__(s): return hash(s.u)
    def __eq__(s, o):
        global n
        n += 1
        if n > 5: raise SystemExit
        if s.u: print("  eq", n, names[id(s)], names[id(o)]); f(s)
        return s.u == o.u
names = {}
def mkR(u, nm): r = R(u); names[id(r)] = nm; return r
def run(label, body):
    global f, n
    print(label); n = 0
    d = collections.OrderedDict()
    f = lambda x: body(d, (x,))
    A, B, C = mkR(False, "A"), mkR(True, "B"), mkR(True, "C")
    try: f(A); f(B); f(C)
    except BaseException as e: print("  ", type(e).__name__, e)
def b1(d, k):
    try: return d[k]
    except KeyError: d[k] = 1
def b2(d, k):
    try: r = d[k]
    except KeyError: d[k] = 1; return
    d.move_to_end(k)
    return r
def b3(d, k):
    if d.get(k) is None: d[k] = 1
    else: d.move_to_end(k)
for b in b1, b2, b3: run(b.__name__, b)
d = collections.OrderedDict.fromkeys("abc")
i = iter(d); next(i); d.move_to_end("c"); d.move_to_end("a", last=False); print(list(i))
i = iter(d); next(i); d.move_to_end("a")
try: next(i)
except RuntimeError as e: print(e)
print(list(d))
for k in "z", []:
    try: d.move_to_end(k)
    except (KeyError, TypeError) as e: print(type(e).__name__, e)
l = [complex(a, b) for a in (.5, -.5, .25, 0., -0.) for b in (0., .5, -.5, 1.5, -1.5)]
print(len({id(x) for x in l}))
