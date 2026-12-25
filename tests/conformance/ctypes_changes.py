"""ctypes: temporaries read at once, functions and arrays changed while their arguments are converted"""
from ctypes import *
import array, gc
def attempt(name, f):
    try: r = f()
    except Exception as e: r = (type(e).__name__, str(e))
    print(name, r)
N = 5_000_000
# temporaries that die as soon as they are read
C = c_char * N
class S(Structure): _fields_ = [("a", c_int), ("b", c_char * N), ("c", c_double), ("d", c_int * 3), ("e", c_char_p), ("f", c_uint, 3), ("g", c_wchar * 5)]
class U(Union): _fields_ = [("s", S), ("t", c_int)]
for i in range(2):
    attempt("item", lambda: C(b"a", b"b")[1])
    attempt("slice", lambda: C(b"a", b"b")[0:4:2])
    attempt("slice 1", lambda: C(b"a", b"b")[0:4])
    attempt("raw", lambda: len(C(b"a", b"b").raw))
    attempt("value", lambda: C(b"a", b"b").value)
    attempt("bytes", lambda: len(bytes(C(b"a", b"b"))))
    attempt("view", lambda: memoryview(C(b"a", b"b"))[1])
    attempt("field", lambda: S(5).a)
    attempt("field c", lambda: S(5, b"x", 2.5).c)
    attempt("field d", lambda: S(5, b"x", 2.5, (1, 2, 3)).d[2])
    attempt("field d[:]", lambda: S(5, b"x", 2.5, (1, 2, 3)).d[:])
    attempt("field e", lambda: S(5, b"x", 2.5, (1, 2, 3), b"text").e)
    attempt("field f", lambda: S(5, b"x", 2.5, (1, 2, 3), b"text", 7).f)
    attempt("field g", lambda: S(5, b"x", 2.5, (1, 2, 3), b"text", 7, "wide").g)
    attempt("union", lambda: U(S(7)).t)
    attempt("union s", lambda: U(S(7)).s.a)
    attempt("pointer", lambda: pointer(S(9)).contents.a)
    attempt("pointer []", lambda: pointer(S(9))[0].a)
    attempt("pointer c", lambda: cast(pointer(C(b"q", b"r")), POINTER(c_char))[1])
    attempt("cast", lambda: cast(C(b"q", b"r"), c_char_p).value)
    attempt("string_at", lambda: string_at(C(b"q", b"r"), 2))
    attempt("byref", lambda: string_at(byref(C(b"q", b"r"), 1), 1))
    attempt("copy", lambda: C.from_buffer_copy(C(b"q", b"r"))[1])
    attempt("from_buffer", lambda: C.from_buffer(C(b"q", b"r"))[1])
    attempt("from_buffer ba", lambda: C.from_buffer(bytearray(N))[1])
    attempt("from_buffer ar", lambda: C.from_buffer(array.array("b", bytes(N)))[1])
    attempt("setitem", lambda: C(b"q").__setitem__(3, b"z"))
    attempt("strlen", lambda: pythonapi.strlen(C(b"q", b"w")))
    attempt("reduce", lambda: len((c_int * 1000000)(4, 5).__reduce__()[1][1][1]))
    a = C(b"q"); resize(a, N + 10); attempt("resized", lambda: (sizeof(a), a[0])); del a
# a function that loses its last name while it runs
F = CFUNCTYPE(c_int, c_int)
def f(x):
    global cb
    del cb; gc.collect(); [F(f) for i in range(20)]; gc.collect()
    return x + 1
for i in range(20): cb = F(f); r = cb(i)
print("callback", r)
qsort = pythonapi.qsort; qsort.restype = None
CMP = CFUNCTYPE(c_int, POINTER(c_int), POINTER(c_int)); n = 0
def cmp(a, b):
    global cc, n
    n += 1
    if n == 3: qsort.argtypes = None; gc.collect(); [CMP(cmp) for i in range(20)]
    return a[0] - b[0]
xs = (c_int * 20)(*[(7 * i) % 20 for i in range(20)]); qsort(xs, 20, 4, CMP(cmp)); print(list(xs))
# errcheck and restype set while the arguments are converted
def setting(what, val):
    g = CFUNCTYPE(c_int, c_int)(("abs", pythonapi))
    class P:
        @property
        def _as_parameter_(self): setattr(g, what, val); return -5
    class T:
        @classmethod
        def from_param(cls, v): setattr(g, what, val); return c_int(-6)
    attempt(what, lambda: g(P())); g.argtypes = [T]; attempt(what, lambda: g(1)); attempt(what, lambda: g(2))
setting("errcheck", lambda r, f, a: ("checked", r, len(a))); setting("restype", c_ubyte); setting("restype", lambda x: x * 100); setting("argtypes", [c_double])
def cbset(x):
    k.errcheck = lambda r, f, a: ("late", r); return x * 2
k = F(cbset); attempt("errcheck in the callback", lambda: k(4))
# order of the conversions, buffers held
class I:
    def __init__(self, v, f=lambda: None): self.v, self.f = v, f
    def __index__(self): self.f(); return self.v
b = bytearray(b"abcdefgh")
attempt("copy order", lambda: (c_char * 2).from_buffer_copy(5, "x"))
attempt("copy clear", lambda: (c_char * 2).from_buffer_copy(b, I(1, b.clear)))
print(b)
attempt("buffer order", lambda: (c_char * 2).from_buffer(5, "x"))
b = bytearray(b"abcdefgh")
attempt("buffer clear", lambda: (c_char * 2).from_buffer(b, I(1, b.clear)))
a = (c_int * 4)(1, 2, 3, 4)
attempt("set in set", lambda: a.__setitem__(1, I(9, lambda: a.__setitem__(1, 8)))); print(a[:])
p = pointer(c_int(5)); q = c_int(6)
attempt("pointer moved", lambda: p.__setitem__(0, I(9, lambda: setattr(p, "contents", q)))); print(p[0], q)
class B(Structure): _fields_ = [("x", c_int, 4), ("y", c_int, 4)]
s = B(1, 2); s.x = I(3, lambda: setattr(s, "y", 5)); print(s.x, s.y)
a[I(1, lambda: a.__setitem__(slice(0, 4), [5, 6, 7, 8]))] = I(1, lambda: a.__setitem__(2, 1)); print(a[:])
class L(list):
    def __getitem__(self, i): a[3 - i] = 77; return super().__getitem__(i)
a[:] = L([1, 2, 3, 4]); print(a[:])
class E:
    def __len__(self): return 4
    def __getitem__(self, i):
        if i == 2: raise KeyError(i)
        return 50 + i
attempt("half", lambda: a.__setitem__(slice(None), E())); print(a[:])
