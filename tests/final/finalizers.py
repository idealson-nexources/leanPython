"""In which order does a collection finish the objects of a cycle, and does a file in it keep what was written?  finalizers.py FOLDER"""
import gc, os, sys
gc.disable()
p = sys.argv[1] + "/order"
class C:
    def __init__(s, n): s.n = n
    def __del__(s): log.append(s.n)
def t(name, survive, make):
    global log; log = []
    x = make()
    for _ in range(survive): gc.collect(0 if survive > 1 else 2)
    del x; gc.collect(); print(name, survive, log)
def f(order):
    def make():
        a, b, c = (C(n) for n in order); d = dict(zip(order, (a, b, c)))
        d["a"].x = d["b"]; d["b"].x = d["c"]; d["c"].x = d["a"]; return d["a"]
    return make
for s in (0, 1, 2):
    for o in ("abc", "cba", "bca"): t(o, s, f(o))
def file():
    l = C("l"); l.l = l; l.f = open(p, "w"); l.f.write("x" * 10); return l
for s in (0, 1, 2): t("file", s, file); print(os.path.getsize(p))
def file2():
    f = open(p, "w"); l = C("l"); l.l = l; l.f = f; f.write("x" * 10); return l
for s in (0, 1, 2): t("file2", s, file2); print(os.path.getsize(p))
