# Lines of files by iteration, `readline` and `readlines`, mixed; `itertools.product` and its state; heaps of tuples with floats.
import heapq, io, itertools, os, tempfile, warnings
warnings.simplefilter("ignore")

d = tempfile.mkdtemp()
name = os.path.join(d, "f")
def text(data, **kw):
    with open(name, "wb") as f: f.write(data)
    return open(name, encoding="utf-8", **kw)

DATA = "un\ndeux é\r\ntrois\rquatre\n\ncinq €".encode()
for nl in None, "", "\n", "\r", "\r\n":
    with text(DATA, newline=nl) as f: print(repr(nl), list(f))
    with text(DATA, newline=nl) as f: print([next(f), f.readline(), f.readline(2), next(f, None), f.readlines()])

# tell() while iterating
with text(DATA) as f:
    f.readline(); print(f.tell())
    next(f)
    try: f.tell()
    except OSError as e: print("OSError", e)
    f.readline()
    try: f.tell()
    except OSError as e: print("OSError", e)
    for _ in f: pass
    print(f.tell())

# lines longer than a chunk, and at its end
for n in 8190, 8191, 8192, 8193, 20000:
    with text(b"a" * n + b"\r\n" + b"b\n" * 5000) as f:
        a = list(f); print(n, len(a), len(a[0]), a[-1], f.readline() == "")
    with text(b"a" * n + b"\r\n" + b"b\r" * 5000, newline="") as f:
        a = list(f); print(n, len(a), len(a[0]), a[-1])

# closed meanwhile, detached, written to, subclass
f = text(b"a\nb\nc\n"); next(f); f.close()
try: next(f)
except ValueError as e: print("ValueError", e)
f = text(b"a\nb\nc\n"); print(next(f)); f.buffer.close()
try: next(f)
except ValueError as e: print("ValueError", e)
f = text(b"a\nb\nc\n"); print(next(f)); b = f.detach()
try: next(f)
except ValueError as e: print("ValueError", e)
print(b.read()); b.close()
f = text(b"a\nb\nc\n"); print(next(f)); f.seek(0); print(next(f)); f.close()
with open(name, "r+") as f:
    print(f.readline()); f.seek(0, 2); f.write("d\n"); f.seek(0); print(f.readlines())
class T(io.TextIOWrapper):
    def readline(self, *a): return super().readline(*a).upper()
with open(name, "rb") as b: print(list(T(b)), next(iter(io.TextIOWrapper(io.BytesIO(b"x\ny"))))) 
class N(io.TextIOWrapper):
    def __next__(self): return "<" + super().__next__() + ">"
with open(name, "rb") as b: print(list(N(b)))
with text(b"a\nb\n") as f, open(os.path.join(d, "g"), "w") as g:
    g.writelines(f)
print(open(os.path.join(d, "g")).read().split())
with text(b"ok\n\xff\nx\n") as f:
    try: print(list(f))
    except UnicodeDecodeError as e: print(e)
os.remove(os.path.join(d, "g")); os.remove(name); os.rmdir(d)

P = itertools.product
print(list(P()), list(P([])), list(P("ab", [])), list(P("ab")), list(P(range(3), "xy", [None])))
print(list(P("ab", repeat=3)), list(P("ab", "c", repeat=2)), list(P("ab", repeat=0)))
p = P("abc", [1, 2], "xy")
for _ in range(5): print(next(p), p.__reduce__())
q = p.__reduce__(); r = q[0](*q[1]); r.__setstate__(q[2]); print(list(r) == list(p), next(p, "end"), next(r, "end"), p.__reduce__())
p = P("abc", [1, 2]); print(p.__reduce__())
for s in (0, 0), (2, 0), (2, 1), (-5, 9), (1, 1):
    p = P("abc", [1, 2]); p.__setstate__(s); print(s, p.__reduce__(), list(p))
for bad in (1,), "ab", 5, (1, "x"):
    try: P("abc", [1, 2]).__setstate__(bad)
    except (TypeError, ValueError) as e: print(type(e).__name__, e)
p = P("ab", []); p.__setstate__((1, 0)); print(list(p), p.__reduce__())
a = list(P(range(3), repeat=2)); print(len({id(x) for x in a}), a[0], a[-1])
big = P(*[range(1000)] * 7); big.__setstate__((999,) * 6 + (998,)); print(next(big), next(big, "end"))
big.__setstate__((999,) * 7) if 0 else None
class K:
    def __del__(self): print("del", end=" ")
p = P([K()], repeat=2); x = next(p); print(next(p, None), len(x)); del p; print("p"); del x; print("x")
for kw in {"repeat": -1}, {"repeat": "a"}, {"other": 1}, {"repeat": 1, "other": 2}:
    try: P("a", **kw)
    except (TypeError, ValueError) as e: print(type(e).__name__, e)

nan = float("nan")
print((nan,) < (nan,), (nan,) <= (nan,), (nan, 1) < (nan, 2), (float("nan"), 1) < (float("nan"), 2), (float("nan"), 2) > (1.0, 1))
print([(1.0, 2) < (1.0, 3), (1.0, 2) > (2.0, 1), (1.5,) >= (1.5,), (2.0,) >= (1.0,), (-0.0, 1) < (0.0, 2), (1.0, 2) < (1, 3), (1, 5) < (1.0, 6)])
print([a < b for a in [(1.0,), (nan,), (2.0,)] for b in [(1.0,), (nan,), (2.0,)]], [a <= b for a in [(1.0,), (nan,), (2.0,)] for b in [(1.0,), (nan,), (2.0,)]])
import random
r = random.Random(3); xs = [r.random() for _ in range(300)]
print(heapq.nsmallest(5, xs) == sorted(xs)[:5], heapq.nlargest(5, xs) == sorted(xs)[:-6:-1], heapq.nsmallest(3, [(x, i) for i, x in enumerate(xs)]) == sorted((x, i) for i, x in enumerate(xs))[:3])
h = []
for i, x in enumerate(xs): heapq.heappush(h, (x, -i))
print([heapq.heappop(h) for _ in xs] == sorted((x, -i) for i, x in enumerate(xs)))
