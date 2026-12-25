"""The C API reached with ctypes, buffers that are not contiguous, and itertools.product."""
import ctypes
import itertools
import re
from ctypes import PYFUNCTYPE, c_char_p, c_int, c_long, c_size_t, c_ssize_t, c_void_p, py_object

early = py_object([1, 2])
api = ctypes.pythonapi


def fn(name, res, *args):
    f = getattr(api, name)
    f.restype = res
    f.argtypes = args
    return f


def show(f):
    try:
        print(f())
    except Exception as e:
        print(type(e).__name__, "" if isinstance(e, SystemError) else e)


def objects():
    print(fn("PyObject_Repr", py_object, py_object)(early))
    print(fn("PyLong_AsLong", c_long, py_object)(42))
    append = fn("PyList_Append", c_int, py_object, py_object)
    data = [1]
    for i in range(600):
        assert append(data, i) == 0
    print(len(data), sum(data))
    show(lambda: fn("PyLong_AsLong", c_long, py_object)("a"))
    show(lambda: append((), 1))
    d = {}
    fn("PyDict_SetItemString", c_int, py_object, c_char_p, py_object)(d, b"key", data[:3])
    print(d)
    show(lambda: fn("PyObject_GetAttrString", py_object, py_object, c_char_p)(d, b"nothing"))
    new = fn("PyList_New", py_object, c_ssize_t)
    print(new(0))
    print(fn("PyObject_Size", c_ssize_t, py_object)("héllo"))
    print(py_object.in_dll(api, "PyExc_ValueError").value)


def capsules():
    name = b"a.b"
    new = fn("PyCapsule_New", py_object, c_void_p, c_char_p, c_void_p)
    get = fn("PyCapsule_GetPointer", c_void_p, py_object, c_char_p)
    c = new(1234, name, None)
    print(get(c, name), fn("PyCapsule_GetName", c_char_p, py_object)(c))
    show(lambda: get(c, b"other"))


def formats():
    f = api.PyUnicode_FromFormat
    f.argtypes = (c_char_p,)
    f.restype = py_object
    print(f(b"%s %d %c %zu", c_char_p(b"text"), c_int(-3), c_int(0x20AC), c_size_t(7)))
    print(f(b"%U|%.2R", py_object("abc"), py_object([1, 2])))


def callbacks():
    seen = []

    def called(a, b):
        seen.append((a, b))
        return {a: b}

    c = PYFUNCTYPE(py_object, py_object, py_object)(called)
    print(c("x", [1]), seen)
    print(fn("PyObject_CallFunctionObjArgs", py_object, py_object)(len, py_object([1, 2, 3]), c_void_p(None)))


def layouts():
    m = memoryview(b"abcd")[::2]
    b = b"abcabc"
    for f in (lambda: b + m, lambda: bytearray(b) + m, lambda: bytes(m), lambda: bytearray(m), lambda: b.find(m), lambda: b.replace(m, b""),
              lambda: b.startswith(m), lambda: b.join([m, m]), lambda: float(m), lambda: int(m), lambda: str(m, "ascii"), lambda: re.match(b"a", m),
              lambda: int.from_bytes(m, "big"), lambda: bytearray(b).extend(m), lambda: b.split(m)):
        show(f)
    a = bytearray(b)
    a[1:2] = m
    print(a)


def products():
    p = itertools.product("ab", range(3), repeat=2)
    first = [next(p) for _ in range(8)]
    print(first[0], first[-1], first[3])
    print(p.__reduce__()[2], len(list(p)))
    q = itertools.product([1, 2], "xy")
    q.__setstate__((0, 1))
    print(list(q), list(q), list(itertools.product()), list(itertools.product([], [1])))


for f in (objects, capsules, formats, callbacks, layouts, products):
    print("--", f.__name__)
    f()
