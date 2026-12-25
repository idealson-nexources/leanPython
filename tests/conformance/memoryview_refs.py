# All views made from one share a buffer, which has one reference to the object
import sys

b = bytes(range(200))
counts = [sys.getrefcount(b)]
m = memoryview(b)
counts.append(sys.getrefcount(b))
views = [memoryview(m), m[2:], m[::3], m.cast('H'), m.toreadonly()]
counts.append(sys.getrefcount(b))
print(counts, [v.obj is b for v in views])
del m
print(sys.getrefcount(b))
del views
print(sys.getrefcount(b))

class B(bytes): pass
s = B(b'abcd')
m = memoryview(s)
print(m.obj is s, bytes(m[1:]), type(m[1:].obj).__name__)

# a bytearray too, which may not change its size meanwhile
a = bytearray(b)
counts = [sys.getrefcount(a)]
m = memoryview(a)
counts.append(sys.getrefcount(a))
views = [memoryview(m), m[2:], m[::3], m.cast('H'), m.toreadonly()]
counts.append(sys.getrefcount(a))
print(counts, [v.obj is a for v in views])
del m
try: a.append(1)
except BufferError as e: print(e)
for v in views: v.release()
print(sys.getrefcount(a)); a.append(1); print(len(a))
a = bytearray(100000); n = sys.getsizeof(a); del a[10:]; print(len(a), sys.getsizeof(a) < n // 100)
a = bytearray(100000); a[:99990] = b""; print(len(a), sys.getsizeof(a) < n // 100); a.clear(); print(len(a), sys.getsizeof(a) < 100)
