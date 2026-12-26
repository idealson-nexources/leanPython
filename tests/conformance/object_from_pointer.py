# `_ctypes.PyObj_FromPtr`: the object whose `id()` is given, texts and bytes too
import gc
from sys import getrefcount
from _ctypes import PyObj_FromPtr

n = 12345
objects = {
    "text": "a text of %d" % n, "wide": "é\u4000\U0001f600 %d" % n, "long": "x" * 100_000 + str(n), "bytes": b"bytes of %d" % n, "long bytes": bytes(300_000) + b"%d" % n,
    "list": [1, 2], "dict": {1: 2}, "class": int, "function": lambda: 0, "None": None, "True": True,
}
for name, o in objects.items():
    back = PyObj_FromPtr(id(o))
    print(name, back is o, type(back) is type(o), back == o)

s = "counted %d" % n
before = getrefcount(s)
again = PyObj_FromPtr(id(s))
print(getrefcount(s) - before)
del again
print(getrefcount(s) - before)

# the object outlives the name that it had
s = "kept %d" % n
back = PyObj_FromPtr(id(s))
del s
gc.collect()
junk = ["other %d" % i for i in range(1000)]
print(back)
many = ["number %d" % i for i in range(5000)]
print(all(PyObj_FromPtr(id(x)) is x for x in many[::50]))

# one object each, whatever makes them
ones = ["", b"", -5, 0, 1, 7, 256] + [chr(i) for i in range(256)] + [bytes([i]) for i in range(256)]
print(all(PyObj_FromPtr(id(x)) is x for x in ones), len(ones))
