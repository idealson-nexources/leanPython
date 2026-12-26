# Attributes of built-in objects that are members, static methods without __self__, the names of builtins in their order.
import _io
import _multiprocessing
import builtins
import contextvars
import decimal
import io
import os
import zlib

print(builtins)


def tried(f):
    try:
        return f()
    except Exception as e:
        return type(e).__name__, str(e)


objects = [
    (io.TextIOWrapper(io.BytesIO(), "utf-8"), "buffer encoding line_buffering write_through errors"),
    (io.BufferedReader(io.BytesIO(b"abc")), "raw"),
    (io.BufferedWriter(io.BytesIO()), "raw"),
    (io.BufferedRandom(io.BytesIO()), "raw"),
    (zlib._ZlibDecompressor(), "eof unused_data needs_input"),
    (_multiprocessing.SemLock(1, 1, 1, "/leanpython%d" % os.getpid(), True), "handle kind maxvalue name"),
]
for o, names in objects:
    for n in names.split():
        d = getattr(type(o), n)
        print(type(o).__name__, n, d, tried(lambda: setattr(o, n, 5)), tried(lambda: delattr(o, n)), tried(lambda: d.__get__(5)))
text = io.TextIOWrapper.__new__(io.TextIOWrapper)
reader = io.BufferedReader.__new__(io.BufferedReader)
print(tried(lambda: reader.raw))
for when in "new", "detached":
    for n in "buffer encoding line_buffering write_through errors".split():
        print(when, n, tried(lambda: getattr(text, n)))
    if when == "new":
        text = objects[0][0]
        text.detach()
objects[1][0].detach()
print(tried(lambda: objects[1][0].raw))
print(repr(contextvars.Token.MISSING), type(contextvars.Token.MISSING), "__module__" in vars(type(contextvars.Token.MISSING)))
print(_io._IOBase.__dict__["__dict__"].__doc__)
mixin = type(decimal.getcontext().flags).__mro__[1]
print([(k, v.__doc__) for k, v in sorted(vars(mixin).items()) if k != "__doc__"])
for q in "str.maketrans", "bytes.maketrans", "bytearray.maketrans", "''.maketrans", "dict.fromkeys", "object.__new__", "len":
    print(q, eval(q).__self__)
print(*(n for n in vars(builtins) if n not in ("quit", "exit", "copyright", "credits", "license", "help", "_")))
for n in "dist", "flot", "lst", "strr":
    try:
        eval(n)
    except NameError as e:
        import traceback
        print(traceback.format_exception_only(e)[-1].strip())
