# Many objects that only a py_object holds, and many that nothing holds any more.
import ctypes
import gc
import weakref


class A:
    def __init__(self, n):
        self.n = n


held = [ctypes.py_object(A(i)) for i in range(1500)]
print(all(p.value.n == i for i, p in enumerate(held)))
seen = [weakref.ref(p.value) for p in held]
del held[100:]
gc.collect()
more = [ctypes.py_object(A(i)) for i in range(3000)]
print(sum(r() is not None for r in seen) < 1500, all(p.value.n == i for i, p in enumerate(held)), all(p.value.n == i for i, p in enumerate(more)))
