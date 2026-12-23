# Which lines made the objects that are alive, and how big they are.
import tracemalloc, os, sys

here = os.path.abspath(__file__)
def where(o):
    t = tracemalloc.get_object_traceback(o)
    return None if t is None else [f.lineno for f in t if os.path.abspath(f.filename) == here]

old = [bytes(5000)]
print(tracemalloc.is_tracing(), tracemalloc.get_traced_memory(), where(old))
try: tracemalloc.take_snapshot()
except RuntimeError as e: print(e)
for n in (0, -1, 70000):
    try: tracemalloc.start(n)
    except ValueError as e: print(e)

tracemalloc.start(3)
print(tracemalloc.is_tracing(), tracemalloc.get_traceback_limit())

class A: pass
def make(n):
    return bytes(n)
def twice(n):
    return [make(n),
            make(n + 1)]

text = "x" * 3000
pair = twice(1000)
a = A()
a.x = "y" * 2000
a.d = {"k": [make(10)]}
joined = "".join(["ab"] * 700)
rows = [str(i) * 100 for i in range(5)]
# (CPython does not see a list, a dict or a tuple that takes the memory of an earlier one)
print("constant", where(text)); print("pair", [where(x) for x in pair]); print("a", where(a), where(a.x), where(a.d["k"][0]))
print("joined", where(joined)); print("rows", {tuple(where(r)) for r in rows}); print("old", where(old), where(old[0]))

def big(line): return sorted(t.size for t in tracemalloc.take_snapshot().traces if t.traceback[-1].lineno == line and t.size > 900 and os.path.abspath(t.traceback[-1].filename) == here)
at = where(pair[0])[-1]
print(at, big(at), big(where(joined)[0]))
del pair
print(big(at))

# the size now, and the greatest one
tracemalloc.clear_traces()
print(where(text), tracemalloc.get_traced_memory()[0] < 3000)
block = make(1 << 20)
size, peak = tracemalloc.get_traced_memory()
print(size >= 1 << 20, size < (1 << 20) + 5000, peak >= size)
del block
size, peak = tracemalloc.get_traced_memory()
print(size < 5000, peak >= 1 << 20)
tracemalloc.reset_peak()
print(tracemalloc.get_traced_memory()[1] < 5000)
n = sum(len(make(200000)) for i in range(20))
size, peak = tracemalloc.get_traced_memory()
print(n, size < 5000, 200000 <= peak < 450000)

s = ""
for i in range(2000): s += "ab"
print(where(s) is not None, 4000 <= max(t.size for t in tracemalloc.take_snapshot().traces) < 9000)

before = tracemalloc.take_snapshot()
kept = [make(3000) for i in range(10)]
stats = [d for d in tracemalloc.take_snapshot().compare_to(before, "lineno") if d.size_diff > 20000]
print([(d.traceback[0].lineno, d.count_diff, d.size_diff) for d in stats])
print(stats[0].traceback.format()[-1].strip())
tracemalloc.stop()
print(tracemalloc.is_tracing(), tracemalloc.get_traced_memory(), where(kept), tracemalloc._get_traces() if hasattr(tracemalloc, "_get_traces") else [])


# The variable of a closure is an object of its own, with what it holds.
def closure():
    held = bytes(5000)
    def inner():
        return held
    return inner


tracemalloc.start()
raw = [bytes([65 + i]) * (i + 1) for i in range(20)]
table = {b: len(b) for b in raw}
print(all(table[bytes([65 + i]) * (i + 1)] == i + 1 for i in range(20)), raw[4] == b"EEEEE", raw[9] + raw[2], bytearray(raw[3]), raw[7][2:5])
f = closure()
cell = f.__closure__[0]
print(cell.cell_contents is f(), tracemalloc.get_object_traceback(f())[0].lineno == closure.__code__.co_firstlineno + 1)
tracemalloc.stop()
