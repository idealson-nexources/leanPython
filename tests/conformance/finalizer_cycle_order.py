"""In which order a collection finishes what it frees, and what the files among it still write: something in a cycle that lived through a collection."""
import gc, gzip, io, os, random, shutil, tempfile, zipfile
gc.disable(); p = tempfile.mkdtemp() + "/order"
class L: pass
class Raw(io.RawIOBase):
    def writable(s): return True
    def write(s, b): got.append(bytes(b)); return len(b)
def text(l): l.f = open(p, "w"); l.f.write("abc")
def buf(l): l.f = open(p, "wb"); l.f.write(b"abc")
def cyc(l): l.f = open(p, "w"); l.f.write("abc"); l.f.buffer.raw.x = l.f
def cyc2(l): l.f = open(p, "w"); l.f.write("abc"); l.f.l = l
def gz(l): l.b = open(p, "wb"); l.g = gzip.GzipFile(fileobj=l.b, mode="wb", mtime=0); l.g.write(b"abc" * 9)
def zf(l): l.z = zipfile.ZipFile(p, "w"); l.z.writestr("a", "abc")
def own(l): l.f = io.TextIOWrapper(io.BufferedWriter(Raw())); l.f.write("abc")
def gen(l):
    def g():
        with open(p, "w") as f: f.write("abc"); yield l
    l.g = g(); next(l.g)
for make in text, buf, cyc, cyc2, gz, zf, own, gen:
    for s in (1, 2):
        got = []; open(p, "w").close()
        l = L(); l.l = l; make(l)
        for _ in range(s): gc.collect()
        del l; gc.collect(); n = os.path.getsize(p)
        print(make.__name__, s, n, got)
shutil.rmtree(os.path.dirname(p))

class C:
    def __init__(s, n): s.n = n; s.l = []
    def __del__(s): log.append(s.n)
r = random.Random(2)
for case in range(40):
    n = r.randrange(2, 9); survive = case % 3; log = []
    o = [C(i) for i in range(n)]
    for _ in range(r.randrange(n, 2 * n + 1)): o[r.randrange(n)].l.append(o[r.randrange(n)])
    k = r.randrange(n)
    for i in range(n): o[i].l.append(o[(i + 1) % n]) if case % 2 else o[i].l.append(o[i])
    if case % 2: x = o[k]; del o
    else:
        x = C(n); x.l += o; x.l.append(x); del o
    for _ in range(survive): gc.collect()
    del x; gc.collect(); print(case % 2, survive, *log)
