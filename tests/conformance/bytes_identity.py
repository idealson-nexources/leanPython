"""Operations on bytes that change nothing: the same object comes back where CPython gives it back, and only there.

After Objects/bytesobject.c and stringlib: for the class bytes itself, not its subclasses; bytearray always makes a new object."""
import array
import copy
import importlib
import io
import operator
import os
import pickle
import re
import sys
import tempfile


class B(bytes):
    pass


def same(name, f, one=True):
    """Is the result the argument, for id() too; does a second call give the same object; the type of the result."""
    out = []
    for kind in bytes, B, bytearray:
        x = kind(b"some text")
        r = f(x)
        out.append(f"{r is x:d}{id(r) == id(x):d}{f(x) is r:d} {type(r).__name__}")
    # b"" and the bytes of one item are single objects
    if one:
        out += [f"{f(x) is x:d}" for x in (b"", b"x")]
    print(name, *out, sep=", ")


none, zz, table = b"", b"zz", bytes(range(256))
print("-- operators")
same("x * 1", lambda x: x * 1)
same("1 * x", lambda x: 1 * x)
same("x * True", lambda x: x * True)
same("__mul__", lambda x: x.__mul__(1))
same("__rmul__", lambda x: x.__rmul__(1))
same("operator.mul", lambda x: operator.mul(x, 1))
same("x + b''", lambda x: x + none)
same("b'' + x", lambda x: none + x)
same("__add__", lambda x: x.__add__(none))
same("b''.__add__", none.__add__)
same("x + bytearray()", lambda x: x + bytearray())
same("bytearray() + x", lambda x: bytearray() + x, False)
same("x + memoryview", lambda x: x + memoryview(none))
same("b'' + memoryview", lambda x: none + memoryview(x), False)
same("b''.__add__(memoryview)", lambda x: none.__add__(memoryview(x)), False)
same("operator.concat", lambda x: operator.concat(x, none))
for text in b"some text", bytearray(b"some text"):
    x = text
    x += b""
    x *= 1
    print(x is text)

print("-- slices")
same("x[:]", lambda x: x[:])
same("x[0:100]", lambda x: x[0:100])
same("x[-100:]", lambda x: x[-100:])
same("x[::1]", lambda x: x[::1])
same("__getitem__", lambda x: x.__getitem__(slice(None)))
same("operator.getitem", lambda x: operator.getitem(x, slice(None)))

print("-- copies")
same("bytes(x)", bytes)
same("bytes.__new__", lambda x: bytes.__new__(bytes, x))
same("copy.copy", copy.copy)
same("copy.deepcopy", copy.deepcopy)
same("bytes(memoryview(x))", lambda x: bytes(memoryview(x)), False)
x, y = b"some text", B(b"some text")
print(x.__bytes__() is x, y.__bytes__() is y, y.__bytes__() is y.__bytes__(), type(y.__bytes__()).__name__)
print(x.__getnewargs__()[0] is x, x.__getnewargs__() == (x,), y.__getnewargs__()[0] is y.__getnewargs__()[0])
print(memoryview(x).tobytes() is x, memoryview(x).tobytes() is memoryview(x).tobytes(), x.decode().encode() is x.decode().encode())
print(os.fspath(x) is x, os.fspath(y) is y, os.fsencode(x) is x)
z = array.array("B", x)
print(z.tobytes() is z.tobytes(), pickle.loads(pickle.dumps(x)) is x, len({id(i) for i in pickle.loads(pickle.dumps([x, x]))}))

print("-- methods")
for name in "strip", "lstrip", "rstrip":
    same(name, lambda x: getattr(x, name)())
    same(name + " zz", lambda x: getattr(x, name)(zz))
same("replace", lambda x: x.replace(zz, b"y"))
same("replace delete", lambda x: x.replace(zz, b""))
same("replace one byte", lambda x: x.replace(b"z", b"y"))
same("replace longer", lambda x: x.replace(b"z", b"yy"))
same("replace b'' by b''", lambda x: x.replace(b"", b""))
same("replace count 0", lambda x: x.replace(b"x", b"y", 0))
same("replace b'' count 0", lambda x: x.replace(b"", b"y", 0))
same("join", lambda x: none.join([x]))
same("join a tuple", lambda x: b", ".join((x,)))
same("join an iterator", lambda x: b", ".join(iter([x])))
same("join itself", lambda x: x.join([x]))
for name in "ljust", "rjust", "center":
    same(name, lambda x: getattr(x, name)(0))
    same(name + " len", lambda x: getattr(x, name)(len(x), b"-"))
same("zfill", lambda x: x.zfill(0))
same("zfill len", lambda x: x.zfill(len(x)))
same("translate None", lambda x: x.translate(None))
same("translate table", lambda x: x.translate(table))
same("translate delete", lambda x: x.translate(None, b"z"))
same("translate both", lambda x: x.translate(table, b"z"))
same("removeprefix", lambda x: x.removeprefix(zz))
same("removeprefix b''", lambda x: x.removeprefix(none))
same("removesuffix", lambda x: x.removesuffix(zz))
same("removesuffix b''", lambda x: x.removesuffix(none))
same("partition", lambda x: x.partition(zz)[0])
same("rpartition", lambda x: x.rpartition(zz)[2])
same("split", lambda x: x.split(zz)[0])
same("split one byte", lambda x: x.split(b"z")[0])
same("split 0", lambda x: x.split(b"x", 0)[0])
same("rsplit", lambda x: x.rsplit(zz)[0])
same("rsplit 0", lambda x: x.rsplit(b"x", 0)[0])
same("splitlines", lambda x: (x.splitlines() or [none])[0])

print("-- always new, though equal")
for name, f in {
        "expandtabs": lambda x: x.expandtabs(), "lower": lambda x: x.lower(), "swapcase": lambda x: x.swapcase().swapcase(),
        "%": lambda x: x % (), "%b": lambda x: b"%b" % x, "replace": lambda x: x.replace(b"x", b"x"), "x[::-1]": lambda x: x[::-1][::-1],
        "join two": lambda x: none.join([x, none]), "split None 0": lambda x: x.split(None, 0)[0]}.items():
    for kind in bytes, B:
        x = kind(b"some text")
        r = f(x)
        print(name, r == x, r is x, r is f(x), type(r).__name__, end="; ")
    print()

print("-- a word, a line")
one, line, lines = b"word", b"a line\n", b"two\nlines"
print(one.split()[0] is one, one.rsplit(None, 1)[0] is one, one.split(None, 0)[0] is one, one.splitlines()[0] is one)
print(line.splitlines(True)[0] is line, line.splitlines()[0] is line, lines.splitlines()[0] is lines, B(one).split()[0] is one)
print(b" word"[1:] is one, b"word word".split()[0] is one)
sep = b"--"
print(b"a--b".partition(sep)[1] is sep, b"a--b".rpartition(sep)[1] is sep, bytearray(b"a--b").partition(sep)[1] is sep)
y = B(b"text")
print(y.partition(sep)[0] is y, y.rpartition(sep)[2] is y, type(y.partition(sep)[1]).__name__)

print("-- io, re")
same("BytesIO.getvalue", lambda x: x if type(x) is B else io.BytesIO(x).getvalue())
file = io.BytesIO(one)
print(file.getvalue() is one, file.read() is one, file.read(), file.seek(1), file.read() == b"ord", file.getvalue() is file.getvalue())
same("re.sub", lambda x: re.sub(zz, b"y", x))
same("re.split", lambda x: re.split(zz, x)[0])
same("match.group", lambda x: re.match(b"(?s).*", x).group())
same("match[1]", lambda x: re.match(b"(?s)(.*)", x)[1])
same("match.groups", lambda x: re.match(b"(?s)(.*)", x).groups()[0])
same("findall", lambda x: re.findall(b"(?s)^.*", x)[0])

print("-- single objects")
x = b"a-b"
empty, a, minus = b"", b"a", b"-"
print(x[:0] is empty, x[5:] is empty, bytes() is empty, bytes(0) is empty, b"".join([]) is empty, x.strip(b"ab-") is empty)
print(x[:1] is a, x[1:2] is minus, bytes([97]) is a, x.split(b"-")[0] is a, x.strip(b"ab") is minus, x.partition(b"-")[1] is minus)
print(id(x[:1]) == id(a), id(x[:0]) == id(empty), bytearray(a)[:] is bytearray(a), a is minus, a is empty)
print(len({id(bytes([i])) for i in range(256)}), len({id(bytes([65])) for i in range(256)}))
print(B() is B(), B(a) is B(a), B() is empty, B(a)[:] is a)

print("-- tuples follow the same rule")


class T(tuple):
    pass


t, u = (1, 2), T((1, 2))
for name, f in {
        "x[:]": lambda x: x[:], "x[0:9]": lambda x: x[0:9], "x * 1": lambda x: x * 1, "1 * x": lambda x: 1 * x, "x + ()": lambda x: x + (),
        "() + x": lambda x: () + x, "tuple": tuple, "copy": copy.copy, "__getnewargs__": lambda x: x.__getnewargs__()[0]}.items():
    print(name, f(t) is t, f(u) is u, f(u) is f(u), type(f(u)).__name__)

print("-- constants")


def consts():
    return b"constant", b"constant", (b"constant", 1)[0]


p, q, r = consts()
print(p is q, q is r, p is consts()[0])
with tempfile.TemporaryDirectory() as d:
    with open(os.path.join(d, "module_with_bytes.py"), "w") as f:
        f.write("""FIRST = b"a constant of the module"
SECOND = b"a constant of the module"
def both():
    return b"a constant of the module", b"a constant " b"of the module"
""")
    sys.path.insert(0, d)
    import module_with_bytes as m
    print(m.FIRST is m.SECOND, m.FIRST is m.both()[0], m.both()[0] is m.both()[1])
    # and from the compiled code that was kept
    m = importlib.reload(m)
    print(m.FIRST is m.SECOND, m.FIRST is m.both()[0], m.both()[0] is m.both()[1])
f = lambda x: x.y.z
g = lambda a: a.b.c
print(f.__code__.co_linetable is g.__code__.co_linetable, f.__code__.co_code is f.__code__.co_code)
