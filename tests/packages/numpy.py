"""Prints computed values, to be compared with those of CPython (numpy.out)."""
import io
import json
import math
import operator
import pickle
import struct

import numpy as np


def show(name, f):
    try:
        r = f()
    except Exception as e:
        print(name, "raises", type(e).__name__)
    else:
        print(name, type(r).__name__, r.tolist() if isinstance(r, np.ndarray) else repr(r))


# scalars: those that derive from a type of Python, and the others
for t, a, b in [(np.float64, 2.5, 3), (np.float32, 2.5, 3), (np.float16, 2.5, 3), (np.longdouble, 2.5, 3), (np.int8, 7, 2),
                (np.int64, 7, 2), (np.uint32, 7, 2), (np.bool_, True, False), (np.complex64, 1 + 2j, 2), (np.complex128, 1 + 2j, 2)]:
    x = t(a)
    print("==", t.__name__, repr(x), str(x), x == a, a == x, hash(x) == hash(a), bool(x), x.item(), x.dtype, x.tobytes().hex()[:20])
    for op in "add sub mul truediv floordiv mod pow lt eq".split():
        f = getattr(operator, op)
        show(op, lambda: f(x, b))
        show("r" + op, lambda: f(b, x))
    for f in (operator.neg, abs, float, int, complex, round, math.sqrt, "{:.3}".format, "%s".__mod__, "%.2f".__mod__, json.dumps, pickle.dumps):
        show(f.__name__, lambda: pickle.loads(f(x)) if f is pickle.dumps else f(x))
x = np.float64(2.5)
print(x.is_integer(), x.hex(), x.as_integer_ratio(), struct.pack("<d", x), isinstance(x, float), sum([1.0, x]), max(1.0, x), divmod(7.0, x))
print([1.0, 2.5].index(x), {2.5: "a"}[x], sorted([x, 1.5, np.float64(0.5)]), f"{x:08.3f}", range(5)[np.int64(3)], [0, 1, 2][np.int8(1)])
s, b = np.str_("aé"), np.bytes_(b"ab\0c")
print(repr(s), s + "z", "z" + s, len(s), s.upper(), s == "aé", {"aé": 1}[s], s[1], s * 2, "%s" % s, isinstance(s, str), s.encode())
print(repr(b), b + b"z", b"z" + b, len(b), b == b"ab\0c", b[1], b * 2, isinstance(b, bytes))
print(np.datetime64("2026-01-02") + np.timedelta64(3, "D"), np.datetime64("2026-01-02T03:04") - np.datetime64("2026-01-01"))
print(np.finfo(float).eps, 4 * np.finfo(float).eps, np.finfo(np.float32).max, np.iinfo(np.int16), np.pi * np.float64(2))

# arrays
a = np.arange(12.0).reshape(3, 4) / 7
for name in "sum mean std var min max argmin argmax prod cumsum ptp round".split():
    f = getattr(np, name)
    show(name, lambda: f(a))
    if name != "round":
        show(name + " axis", lambda: f(a, axis=1))
for name in "sqrt exp log1p sin arctan2 hypot floor sign isfinite".split():
    f = getattr(np, name)
    show(name, lambda: np.round(f(a, a + 1) if f.nin == 2 else f(a), 9))
show("percentile", lambda: np.percentile(a, [10, 50, 90]))
show("median", lambda: np.median(a))
show("average", lambda: np.average([1, 2, 3], weights=[3, 1, 1]))
show("matmul", lambda: a @ a.T)
show("einsum", lambda: np.einsum("ij,kj->ik", a, a))
show("concatenate", lambda: np.concatenate([0.1 * a[0], a[1], [10 * a[1, 1]]]))
show("where", lambda: np.where(a > 0.5, a, -1))
show("fancy", lambda: a[[0, 2], [1, 3]])
show("mask", lambda: a[a > 1])
show("sort", lambda: np.sort(-a, axis=None))
show("unique", lambda: np.unique([3, 1, 3, 2], return_counts=True)[1])
show("searchsorted", lambda: np.searchsorted([1, 3, 5], [0, 3, 6]))
show("histogram", lambda: np.histogram([1, 2, 2, 5], bins=4)[0])
show("linspace", lambda: np.linspace(0, 1, 5))
show("interp", lambda: np.interp([0.5, 1.5], [0, 1, 2], [0, 10, 30]))
show("polyfit", lambda: np.round(np.polyfit([0, 1, 2], [1, 3, 5], 1), 9) + 0.0)
show("solve", lambda: np.round(np.linalg.solve([[2.0, 1], [1, 3]], [3.0, 5]), 9))
show("det", lambda: round(float(np.linalg.det([[2.0, 1], [1, 3]])), 9))
show("eigvalsh", lambda: np.round(np.linalg.eigvalsh([[2.0, 1], [1, 3]]), 9))
show("norm", lambda: np.linalg.norm([3.0, 4.0]))
show("fft", lambda: np.round(np.fft.fft([1, 2, 3, 4]), 9))
show("random", lambda: np.random.default_rng(1).integers(0, 100, 5))
show("normal", lambda: np.random.RandomState(1).normal(size=3))
show("strings", lambda: np.char.upper(np.array(["ab", "é"])))
show("frompyfunc", lambda: np.frompyfunc(lambda p, q: p + q, 2, 1)([1, 2], [3, 4]))
show("vectorize", lambda: np.vectorize(lambda p: p * 2.5)([1, 2]))
show("object", lambda: np.array([1, "a", None], dtype=object))
show("shapes", lambda: np.ones(3) + np.ones(2))
show("divide", lambda: np.array([1, 2]) // 2)
print(a, repr(a[0]), repr(np.array(["a", "bc"])), np.array([1.5, 2]).tolist(), [type(v).__name__ for v in a[0]][:2])
r = np.zeros(2, dtype=[("x", "i4"), ("name", "U5"), ("f", "f8")])
r[0] = (3, "abc", 1.5)
print(r, r["x"].tolist(), repr(r[0]["name"]), r[0]["f"] + 1, r.dtype)
f = io.BytesIO()
np.save(f, a)
f.seek(0)
print(np.array_equal(np.load(f), a), np.loadtxt(io.StringIO("1 2\n3 4.5")).tolist(), pickle.loads(pickle.dumps(a)).tolist() == a.tolist())
print(bytes(memoryview(np.array([1, 2], dtype="u1"))), np.frombuffer(b"\1\0\2\0", "<u2").tolist(), a.__array_interface__["shape"])
m = np.ma.array([1.0, 2.0, 3.0], mask=[0, 1, 0])
print(m, m.mean(), m.filled(0).tolist())
print("ok numpy")
