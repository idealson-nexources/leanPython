import gc
import io
import itertools
import os
import tempfile
import codecs
import pegen


def show(f, *a):
    try:
        print(f.__name__, a, repr(f(*a)))
    except Exception as e:
        print(f.__name__, a, type(e).__name__, e)


class Loud:
    def __init__(self, n):
        self.n = n

    def __del__(self):
        print("end of", self.n)


print(pegen.arena([1, 7, 8, 0, 100, 8000, 200, 8192, 20000, 3, 3] * 50, [Loud(i) for i in range(5)] + ["x", None, 3]))
print(pegen.arena(list(range(1000)), [[i] for i in range(300)]))
show(pegen.arena, [2 ** 62], [])
try:
    pegen.arena([2 ** 63 - 1], [Loud("the last")])
except MemoryError:
    print("MemoryError")
gc.collect()

ops = "!%&()*+,-./:;<=>@[]^{|}~$?`\"'a 0\\"
print([(c, pegen.token(c)) for c in ops])
print([(a + b, n) for a in ops for b in ops if (n := pegen.token(a + b)) != 55])
print([("".join(t), n) for t in itertools.product(ops, repeat=3) if (n := pegen.token("".join(t))) != 55])
print(pegen.token_end())

for s in [b"", b"abc", rb"\n\\\'\"\b\f\t\r\v\a\0\12\377", b"\\\nx", rb"a\d\q", rb"ab\400\777", rb"\x41\xfF", rb"\x4", rb"\x", rb"a\x4z\d", b"tail\\",
          b"\xe9\\\xe9", rb"\N{DIGIT ONE}\u0041\U0001F600", rb"\N{NOTHING}\d", rb"\N{", rb"\Nx", rb"\u12", rb"\u12\d", rb"\U00110000\d", rb"\N{a\d}\q",
          rb"\d\400", rb"\400\d", rb"\8"]:
    for errors in [None, "strict", "replace", "ignore", "other"]:
        show(pegen.escape_bytes, s, errors)
        show(pegen.escape_text, s, errors)
    show(pegen.escape_text, s, None, True)
# an error handler that gives another object to decode: its escapes have no address in ours


def other(e):
    e.object = rb"0123456789\w"
    return "<>", 8


codecs.register_error("another", other)
show(pegen.escape_text, rb"\xzz\d", "another")
show(pegen.escape_text, rb"\d\xzz", "another")

for s in ["", "a", "abc", "_", "1a", "a1", "a b", "é\xb5x+", "\u4e2d\u6587!", "x\u0301y", "\u0301", "\U0001d49c1 ", "a\U0001f600", "a" * 1000]:
    print(ascii(s[:20]), pegen.scan(s), s.isidentifier())
print(pegen.intern())

with tempfile.TemporaryDirectory() as d:
    p = os.path.join(d, "f")
    for data in [b"", b"one\ntwo\r\nthree\rfour\r\r\n\n", b"\r", b"x\r", b"0123456789\r\n0123456789", b"\0a\n\0"]:
        with open(p, "wb") as f:
            f.write(data)
        for size in [1, 2, 5, 11, 12, 200]:
            print(data, size, pegen.lines(p, size))
    with open(p) as f:
        fd = pegen.dup(f.fileno())
        print(fd != f.fileno(), os.get_inheritable(fd), os.path.sameopenfile(fd, f.fileno()))
        os.close(fd)
try:
    pegen.dup(-1)
except OSError as e:
    print(type(e), e)

print(pegen.threads())
print(pegen.constants())
print(pegen.constants() == pegen.constants(), {type(x) for x in pegen.constants()} == {str, int, bytes, tuple})
print(pegen.uses(io.StringIO("first\nsecond\n")))
print(pegen.dummy())
gc.collect()
print(pegen.constants()[:6])
