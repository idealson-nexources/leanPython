# The arguments of the methods of streams are read before the state of the stream: the `__index__` or the `__buffer__` of one of them may write to
# it, cut it, or close it.
import io
import os
import tempfile


def r(f, *a):
    try:
        return f(*a)
    except Exception as e:
        return f"{type(e).__name__}: {e}"


class Index:
    def __init__(self, n, f):
        self.n, self.f = n, f

    def __index__(self):
        self.f()
        return self.n


class Buffer:
    def __init__(self, f):
        self.f = f

    def __buffer__(self, flags):
        self.f()
        return memoryview(b"12345")


# streams in memory
kinds = {"StringIO": (lambda: io.StringIO("abc\ndef\nghi"), "ZZ"), "BytesIO": (lambda: io.BytesIO(b"abc\ndef\nghi"), b"ZZ")}
hooks = {"write": lambda s, w: s.write(w), "cut": lambda s, w: s.truncate(3), "close": lambda s, w: s.close(), "seek": lambda s, w: s.seek(9)}
calls = {
    "read": lambda s, i: s.read(i(4)),
    "readline": lambda s, i: s.readline(i(4)),
    "readlines": lambda s, i: s.readlines(i(4)),
    "seek": lambda s, i: s.seek(i(4)),
    "whence": lambda s, i: s.seek(0, i(1)),
    "whence 2": lambda s, i: s.seek(0, i(2)),
    "truncate": lambda s, i: s.truncate(i(4)),
}
for kind, (new, w) in kinds.items():
    for hook, h in hooks.items():
        for name, call in calls.items():
            s = new()
            s.seek(2)
            x = r(call, s, lambda n: Index(n, lambda: h(s, w)))
            print(kind, name, hook, x, r(s.tell), r(s.getvalue), sep="; ")
for hook in "write", "cut", "seek":
    h = hooks[hook]
    for name, call in {
        "write": lambda s, b: s.write(b),
        "writelines": lambda s, b: s.writelines([b"1", b, b"2"]),
        "setstate": lambda s, b: s.__setstate__((b, 1, None)),
        "init": lambda s, b: s.__init__(b),
    }.items():
        s = io.BytesIO(b"abc\ndef\nghi")
        s.seek(2)
        x = r(call, s, Buffer(lambda: h(s, b"ZZ")))
        print("BytesIO", name, hook, x, r(s.tell), r(s.getvalue), sep="; ")

# a view of a BytesIO forbids all writes, also those that change no size
b = io.BytesIO(b"abc")
m = b.getbuffer()
for f in (lambda: b.write(b"x"), lambda: b.write(b""), lambda: b.writelines([]), lambda: b.writelines([b"q"]), lambda: b.truncate(9), lambda: b.truncate(-1),
          b.truncate, lambda: b.__setstate__((b"", 0, None)), b.close, lambda: b.seek(1), lambda: b.read(1)):
    print(r(f), bytes(m), b.tell())
m.release()

# arguments of a wrong type, in an open and in a closed stream
for new in kinds.values():
    for closed in False, True:
        for name, *a in (("read", "x"), ("readline", "x"), ("readlines", "x"), ("readlines", 2.5), ("readlines", True), ("readlines", 1 << 70), ("seek", "x"),
                         ("seek", 0, "x"), ("seek", 0, 5), ("seek", 0, 1 << 40), ("seek", 0, None), ("seek", -1), ("seek", -1, 1), ("seek", 1 << 70),
                         ("truncate", "x"), ("truncate", -1), ("write", 1), ("writelines", 3), ("read", 1 << 80), ("__setstate__", 3)):
            s = new[0]()
            if closed:
                s.close()
            print(name, a, r(getattr(s, name), *a))


# what is left of a state that is refused
class B(io.BytesIO):
    pass


class S(io.StringIO):
    pass


for new, *states in ((lambda: B(b"xyz"), (b"12345", "a", 3), (b"12345", -4, 3), (b"12345", 1, 3), (b"12345", 1 << 70, 3), (3, "a", 3), (b"12", True, {"a": 1})),
                     (lambda: S("xyz"), ("12345", "\n", "a", 3), ("12345", "", -4, 3), ("12345", None, 1, 3), ("12345", 3, 1, 3), (3, None, 1, 3),
                      ("s", None, 1 << 70, 3), ("12\r\n", "\r", 3, {"a": 1}))):
    for state in states:
        s = new()
        s.seek(2)
        print(state, r(s.__setstate__, state), r(s.getvalue), r(s.tell), vars(s))
b = io.BytesIO(b"abc")
b.seek(2)
print(r(b.__init__, 3), b.getvalue(), b.tell(), r(b.__init__, b"q"), b.getvalue(), b.tell())
b.close()
print(r(b.__init__), b.closed, r(b.__init__, bytearray(b"q")), b.closed, r(b.__init__, b"q"), b.closed, r(b.read))
print(r(io.StringIO, "", 3), r(io.StringIO, 3, "x"), r(io.StringIO, 3), r(lambda: io.TextIOWrapper(io.BytesIO(), newline=3)), sep="; ")

# the other streams
fd, path = tempfile.mkstemp()
os.close(fd)
kinds = {
    "FileIO": lambda: io.FileIO(path, "w+"),
    "BufferedRandom": lambda: open(path, "w+b"),
    "BufferedReader": lambda: open(path, "rb"),
    "BufferedWriter": lambda: open(path, "wb"),
    "TextIOWrapper": lambda: open(path, "w+"),
    "BufferedRWPair": lambda: io.BufferedRWPair(io.BytesIO(b"abc"), io.BytesIO()),
}
calls = {
    "read": ("x",), "read1": ("x",), "readline": ("x",), "readlines": ("x",), "readinto": (3,), "readinto1": (3,), "peek": ("x",), "write": (1.5,),
    "writelines": (3,), "seek": ("x",), "seek 0,": (0, "x"), "truncate": ("x",), "tell": (), "flush": (), "isatty": (), "readable": (), "readall": (),
}
for kind, new in kinds.items():
    for call, a in calls.items():
        name = call.split()[0]
        s = new()
        if not hasattr(s, name):
            s.close()
            continue
        out = [r(getattr(s, name), *a)]
        s.close()
        out.append(r(getattr(s, name), *a))
        if name in ("read", "read1", "readline", "readlines", "peek", "seek"):
            s = new()
            if kind in ("FileIO", "BufferedRandom", "TextIOWrapper"):
                s.write("abc" if kind == "TextIOWrapper" else b"abc")
                s.seek(0)
            out.append(r(getattr(s, name), *((0, Index(0, s.close)) if len(a) == 2 else (Index(1, s.close),))))
        print(kind, call, *(str(x).replace(path, "PATH") for x in out), sep="; ")
os.unlink(path)


class T(io.TextIOWrapper):
    def flush(self):
        print("flush", end=" ")
        super().flush()


class I:
    def __index__(self):
        return 2


for name, *a in (("seek", 2.0), ("seek", "2"), ("seek", I()), ("seek", 0.0, 1), ("seek", "a", 1), ("seek", "", 2), ("seek", 0, 2), ("seek", 3), ("seek", -1),
                 ("seek", -1.5), ("seek", 0, 3), ("seek", True), ("seek", None), ("truncate", 2), ("truncate",), ("truncate", "a"), ("tell",), ("read", 1),
                 ("close",), ("readline", 1.5)):
    s = T(io.BytesIO(b"abcdef"))
    print(name, *(x if type(x) is not I else "I" for x in a), r(getattr(s, name), *a), r(s.read), sep="; ")
    s.close()
s = T(io.BytesIO(b"abcdef"))
print(r(lambda: s.reconfigure(encoding="ascii")), r(s.read))
s.close()


class Base(io.BufferedIOBase):
    pass


print(r(Base().read, "x"), r(Base().read1, "x"), r(Base().seek, "x"), r(Base().seek, 1, 2), r(Base().truncate, "x"), r(Base().write, 1), sep="; ")
print()
