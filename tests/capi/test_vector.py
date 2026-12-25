import sys, vector
def f(a, b=2, *, c=3): return a, b, c
def show(*a, **k):
    try: return f(*a, **k)
    except Exception as e: return repr(e)
for kind in 1, 2, 3, 0:
    vector.set(f, kind)
    print(kind, show(1), show(1, b=5), show(1, 2, c=4), show(), [show(i) for i in range(3)])
def one(x): return x + 1
def many(): return [one(i) for i in range(100)][-1]
print(many()); vector.set(one, 1); print(many(), list(map(one, [1])))
one.__code__ = (lambda x: x * 2).__code__
print(many()); vector.set(one, 0); print(many())
class X:
    def __getattribute__(self, n): return n
    def __len__(self): return 3
x = X()
def get(): return x.a
print(get(), len(x)); vector.set(X.__getattribute__, 1); print(get())
def gen(n): yield from range(n)
print(list(gen(3))); vector.set(gen, 1); print(gen(3)); vector.set(gen, 2); print(list(gen(2)[0]))

T = vector.Obj
n = sys.getrefcount(T); o = T(); p = T(); print(sys.getrefcount(T) - n); del o; print(sys.getrefcount(T) - n); del p; print(sys.getrefcount(T) - n)

calls = []; kept = []
class Base:
    __slots__ = ()
    def __del__(self):
        calls.append(type(self).__name__)
        if len(calls) < 4: kept.append(self)
@vector.without_gc
class A(Base): __slots__ = ()
class B(Base): __slots__ = ()
for K in A, B:
    calls.clear()
    o = K(); del o
    for i in range(6): kept.clear()
    print(calls)
