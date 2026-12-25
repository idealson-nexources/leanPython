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
