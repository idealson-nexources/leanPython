# sys.getrefcount(class) and Py_REFCNT(class) follow the instances, whatever C has seen: what stands in blocks of C for something that Lean has is not counted twice.
import sys, count
for name, R in ("sys", sys.getrefcount), ("C", count.refcnt):
    class T(count.Base): pass
    a = R(T); n = []
    x = T(); n.append(R(T) - a); y = T(); n.append(R(T) - a); del x, y; n.append(R(T) - a)
    l = [T() for i in range(100)]; n.append(R(T) - a); del l; n.append(R(T) - a)
    print(name, n)
R = sys.getrefcount
class B(count.Base): pass
class T(count.Base):
    def __del__(self): self.__class__ = B
a, b = R(T), R(B); x = T(); n = [R(T) - a, R(B) - b]; del x; print("other class in __del__", n, R(T) - a, R(B) - b)
def ways(seen):
    class A: pass
    class M(type): pass
    if seen:
        for x in A, A(), (A,), [A], M: count.refcnt(x)
    z = R(A); n = [z]
    x = A(); n.append(R(A) - z); count.refcnt(x); n.append(R(A) - z)
    l = [A]; t = (A, A); d = {A: A}; n.append(R(A) - z)
    for y in l, t, d: count.refcnt(y)
    n.append(R(A) - z); m = x.__init__; count.refcnt(m); n.append(R(A) - z)
    del x, y, l, t, d, m; n.append(R(A) - z)
    z = R(M); C = M("C", (), {}); D = M("D", (C,), {}); count.refcnt(D); n.append(R(M) - z)
    return n
print(ways(False), ways(True))
# numbers, texts, bytes and tuples that C holds: once, three times, no more
def held(x):
    z = R(x); n = []
    for k in 1, 2, -1, -2: count.hold(x, k); n.append(R(x) - z)
    return n
for x in "".join(("content", "-type")), "é".join("ab"), bytes(3), (x, [1]), float("2.5"), int("9" * 30), 2 ** 40 + z if (z := len("ab")) else 0, [], {}, count.Base(): print(type(x).__name__, held(x))
