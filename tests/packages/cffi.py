"""Both modes of cffi: libraries opened at run time (ABI), and a module compiled by it (API)."""
import sys
import tempfile

import _cffi_backend
import cffi

assert _cffi_backend.__version__ == cffi.__version__

ffi = cffi.FFI()
ffi.cdef("""
    int abs(int);
    size_t strlen(const char *);
    int snprintf(char *, size_t, const char *, ...);
    void qsort(void *, size_t, size_t, int (*)(const void *, const void *));
    typedef struct { int quot; int rem; } div_t;
    div_t div(int, int);
    struct point { short x; double y; unsigned flag : 3; struct point *next; };
""")
C = ffi.dlopen(None)
assert C.abs(-3) == 3 and C.strlen(b"hello") == 5
buf = ffi.new("char[]", 32)
assert C.snprintf(buf, 32, b"%d-%s", ffi.cast("int", 42), ffi.new("char[]", b"xy")) == 5
assert ffi.string(buf) == b"42-xy"
r = C.div(17, 5)
assert (r.quot, r.rem) == (3, 2)
p = ffi.new("struct point *", {"x": 7, "y": 1.5, "flag": 5})
q = ffi.new("struct point *", [1, 2.5, 1, p])
assert (q.next.x, q.next.y, q.next.flag) == (7, 1.5, 5)
assert ffi.sizeof("struct point") == 32 and ffi.offsetof("struct point", "y") == 8

numbers = ffi.new("int[]", [5, 3, 9, 1])


@ffi.callback("int(const void *, const void *)")
def compare(a, b):
    return ffi.cast("int *", a)[0] - ffi.cast("int *", b)[0]


C.qsort(numbers, 4, 4, compare)
assert list(numbers) == [1, 3, 5, 9]
handle = ffi.new_handle(compare)
assert ffi.from_handle(handle) is compare
freed = []
x = ffi.gc(ffi.new("int *"), lambda _: freed.append(1))
del x
assert freed == [1]
data = bytearray(b"abcd")
ffi.from_buffer(data)[1] = b"X"
assert data == b"aXcd"
try:
    C.abs("a")
except TypeError:
    pass
else:
    raise AssertionError("no TypeError")

with tempfile.TemporaryDirectory() as d:
    b = cffi.FFI()
    b.cdef("""
        int add(int, int);
        #define LIMIT ...
        typedef struct { int a; ...; } rec;
        int total(rec *, int);
        extern "Python" int twice(int);
        int apply(int);
    """)
    b.set_source("_demo", """
        #define LIMIT 99
        typedef struct { double hidden; int a; } rec;
        static int add(int a, int b) { return a + b; }
        static int total(rec *r, int n) { int s = 0; while (n--) s += r[n].a; return s; }
        static int twice(int);
        static int apply(int n) { return twice(n) + 1; }
    """)
    b.compile(tmpdir=d)
    sys.path.insert(0, d)
    from _demo import ffi as f, lib

    @f.def_extern()
    def twice(n):
        return 2 * n

    assert lib.add(2, 3) == 5 and lib.LIMIT == 99 and lib.apply(10) == 21
    assert lib.total(f.new("rec[]", [{"a": 1}, {"a": 2}]), 2) == 3
print("ok cffi")
