# comparison by value, layouts given to tobytes, views that C or Python still use
import gc
import struct


def attempt(f, *a):
    try:
        return f(*a)
    except Exception as e:
        return type(e).__name__, str(e)


a = memoryview(struct.pack("4i", 1, 2, 3, -4))
print(a.cast("i") == memoryview(struct.pack("4q", 1, 2, 3, -4)).cast("q"))
print(a.cast("i") == memoryview(struct.pack("4d", 1, 2, 3, -4)).cast("d"))
print(a.cast("i") == memoryview(struct.pack("4d", 1, 2, 3, 4)).cast("d"))
print(a.cast("I") == a.cast("i"), a.cast("c") == a, a == a.cast("b"))
print(memoryview(struct.pack("2d", float("nan"), 0)).cast("d") == memoryview(struct.pack("2d", float("nan"), 0)).cast("d"))
nan = memoryview(struct.pack("d", float("nan"))).cast("d")
print(nan == nan, memoryview(b"\1\0").cast("?") == b"\1\0", memoryview(b"ab").cast("c") == b"ab")

m = memoryview(bytes(range(12))).cast("B", shape=[3, 4])
print(m == memoryview(bytes(range(12))).cast("B", shape=[4, 3]), m == memoryview(bytes(range(12))).cast("B", shape=[3, 4]))
print(m == bytes(range(12)), memoryview(bytes(range(12))) == m)
for order in None, "C", "F", "A":
    print(order, m.tobytes(order).hex())
print(attempt(m.tobytes, "X"), attempt(m.tobytes, b"C"), attempt(m.tobytes, 3))
print(m.tolist(), m.c_contiguous, m.f_contiguous, m.contiguous, m.suboffsets)
s = memoryview(bytes(range(12)))[::-3]
print(s.tobytes("F"), s.tobytes("A"), s.contiguous, s == bytes([11, 8, 5, 2]))
zero = memoryview(struct.pack("i", 7)).cast("B").cast("i", shape=[])
print(zero == memoryview(struct.pack("d", 7)).cast("B").cast("d", shape=[]), zero.tobytes("F"), zero.tolist())

b = bytearray(b"abcdef")
v = memoryview(b)
w = v[1:3]
print(attempt(b.append, 1), v.release(), attempt(b.append, 1), w.release(), attempt(b.append, 1), b)
print(attempt(lambda: v == b), attempt(v.tobytes), v == v)


class Plain:
    pass


class Slots:
    __slots__ = ("x",)


class Empty:
    __slots__ = ()


print([gc.is_tracked(x) for x in (Plain(), Slots(), Empty(), [], {}, (), {1: 2}, {1: []}, 1, "a", b"", Plain, print)])


for f in "efdP":
    m = memoryview(bytearray(8)).cast(f)
    print(f, [attempt(m.__setitem__, 0, v) for v in (1e300, -70000, 2**70, 2**1024, "x", None, -1)])
m = memoryview(bytes(range(24))).cast("B", [2, 3, 4])
print(m[0:1].tolist(), m[::-1].shape, m[1:].tobytes(), m[::-1].tolist())
print(attempt(lambda: m[0]), attempt(lambda: m[0:1, 0:1]), attempt(lambda: m[0, 0]), m[1, 2, 3], attempt(lambda: m[0:1, 1]))
w = memoryview(bytearray(range(24))).cast("B", [2, 3, 4])
print(attempt(w.__setitem__, slice(0, 1), w[1:2]), attempt(w.__setitem__, 0, 1), attempt(w.__setitem__, (0, 0, 0), 99), w.tolist())
print([memoryview(bytes(24)).cast("B", s).__sizeof__() for s in ([], [24], [2, 12], [2, 3, 4])[1:]])
