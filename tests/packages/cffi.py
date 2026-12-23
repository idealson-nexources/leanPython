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

# values that are compared with those of CPython
for t, values in {
    "signed char": (-128, 127), "unsigned char": (0, 255), "short": (-32768,), "unsigned short": (65535,), "int": (-2**31, 2**31 - 1), "unsigned int": (2**32 - 1,),
    "long long": (-2**63, 2**63 - 1), "unsigned long long": (2**64 - 1,), "float": (1.1, -0.0), "double": (1.1, 1e300), "long double": (1.5,), "_Bool": (0, 1),
    "wchar_t": ("é", "\U0001f600"), "char": (b"x",), "float _Complex": (1 + 2j,), "double _Complex": (1.5 - 2j,), "void *": (ffi.NULL,), "int8_t": (-5,), "size_t": (7,),
}.items():
    cell = ffi.new(t + "[2]")
    for v in values:
        try:
            cell[1] = v
            got = float(cell[1]) if t == "long double" else cell[1]
            print(t, ffi.sizeof(t), ffi.alignof(t), type(got).__name__, got if t != "void *" else got == v, bytes(ffi.buffer(cell)[ffi.sizeof(t):])[:10].hex())
        except Exception as e:
            print(t, repr(v), type(e).__name__, e)
for t, v in (("signed char", 128), ("unsigned", -1), ("int", 2**31), ("unsigned long long", 2**64), ("int", 1.5), ("char", "x"), ("int", "a"), ("double", "a")):
    try:
        ffi.new(t + " *", v)
    except Exception as e:
        print(t, v, type(e).__name__, e)
for t, v in (("int", 3.9), ("int", 2**33 + 5), ("unsigned char", -1), ("double", 3), ("float", 1.1), ("char", 65), ("_Bool", 7)):
    c = ffi.cast(t, v)
    print("cast", t, v, repr(c), int(c) if t != "char" else c == ffi.cast("char", b"A"), hash(c) == hash(ffi.cast(t, v)))
ffi.cdef("typedef enum { RED, GREEN = 5, BLUE } color; union u { int i; float f; char c[4]; }; struct bits { int a : 3; unsigned b : 5; long long c; int d[3]; };")
u = ffi.new("union u *", {"f": 1.0})
print(hex(u.i), list(u.c), ffi.cast("color", 5), repr(ffi.cast("color", 6)), int(ffi.cast("color", 0)))
s = ffi.new("struct bits *", {"a": -3, "b": 17, "c": 2**40, "d": [1, 2, 3]})
print(s.a, s.b, s.c, list(s.d), ffi.sizeof("struct bits"), [(n, f.type.cname, f.offset, f.bitshift, f.bitsize) for n, f in ffi.typeof("struct bits").fields])
a = ffi.new("int[5]", [1, 2, 3])
print(ffi.unpack(a, 5), (a + 2)[0], ffi.cast("int *", a) + 3 - a, list(a[1:3]), len(a), a == a + 0, a + 1 > a, repr(ffi.typeof(a)), ffi.getctype("int(*)(int)", "f"))
print(ffi.string(ffi.new("char[]", b"ab\0c")), ffi.unpack(ffi.new("char[]", b"ab\0c"), 4), ffi.string(ffi.new("wchar_t[]", "é日")), ffi.buffer(a, 8)[:])
print("ok cffi")
