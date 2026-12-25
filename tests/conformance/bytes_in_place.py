# the bytes of a buffer whose address a program knows stay where they are, and what is written there changes no other value
import array
import copy
import ctypes
import io
import random
import socket
import struct
from ctypes import addressof, c_ubyte, memmove, memset, pointer, string_at

def content(b): return memoryview(b).tobytes()
def look(name, make, op):
    b = make(); n = len(content(b)); x = (c_ubyte * n).from_buffer(b); ad = addressof(x); p = pointer(x)
    try: op(b); e = ""
    except Exception as ex: e = type(ex).__name__
    good = content(b) == bytes(x) == string_at(ad, n) == bytes(p[0]) and addressof(x) == ad
    memset(ad, 90, 1); x[1] = 91; p.contents[2] = 92
    print(name, good, content(b)[:3] == b"Z[\\" == bytes(x)[:3], e)

B = lambda: bytearray(b"abcdefgh")
def recv(b):
    s, t = socket.socketpair(); s.send(b"123"); t.recv_into(b); s.close(); t.close()
class I:
    def __init__(self, b): self.b = b
    def __index__(self): self.b[1] ^= 1; return 0
def items(b):
    for i in range(3): b[2] ^= 1; yield b"."
for name, op in {
    "reverse": lambda b: b.reverse(), "b[i]": lambda b: b.__setitem__(3, 5), "step": lambda b: b.__setitem__(slice(None, None, 2), b"XXXX"),
    "back": lambda b: b.__setitem__(slice(None, None, -1), b"XXXXYYYY"), "all": lambda b: b.__setitem__(slice(None), b"XXXXYYYY"),
    "itself": lambda b: b.__setitem__(slice(None), b), "list": lambda b: b.__setitem__(slice(None), [1, 2, 3, 4, 5, 6, 7, 8]),
    "part": lambda b: b.__setitem__(slice(2, 4), bytearray(b"XX")), "longer": lambda b: b.__setitem__(slice(2, 4), b"XXX"),
    "+=": lambda b: b.__iadd__(b""), "extend": lambda b: (b.extend(b""), b.extend([])), "*= 1": lambda b: b.__imul__(1), "*= 2": lambda b: b.__imul__(2),
    "init": lambda b: b.__init__(b"12345678"), "del": lambda b: b.__delitem__(slice(0, 0)), "pop": lambda b: b.pop(), "clear": lambda b: b.clear(),
    "readinto": lambda b: io.BytesIO(b"1234").readinto(b), "recv_into": recv, "pack_into": lambda b: struct.pack_into("<I", b, 2, 77777),
    "view": lambda b: memoryview(b).__setitem__(1, 5), "views": lambda b: memoryview(b)[::2].__setitem__(slice(None), b"1234"),
    "cast": lambda b: memoryview(b).cast("I").__setitem__(1, 5), "shuffle": lambda b: random.Random(1).shuffle(b),
    "index": lambda b: (b.find(b"a", I(b)), b[I(b)], b[I(b):2], b.startswith(b"a", I(b)), b.__setitem__(I(b), 7), b.center(I(b))),
    "join": lambda b: b.join(items(b)), "memmove": lambda b: memmove((c_ubyte * 8).from_buffer(b), b"87654321", 8),
}.items(): look(name, B, op)

# values made of the bytes are other bytes
def kept(name, make, *uses):
    out = []
    for use in uses:
        b = make(); x = (c_ubyte * len(content(b))).from_buffer(b); ad = addressof(x)
        v = use(b); was = repr(v); x[0] = 48; memset(ad + 1, 49, 1); b[2] = 50; b[-1] = 51
        out.append(repr(v) == was and content(b) == bytes(x) == string_at(ad, len(x)))
    print(name, out)
same = lambda b: b[:], copy.copy, copy.deepcopy, bytes, bytearray, lambda b: b * 1, lambda b: b + b[:0], lambda b: b.__reduce_ex__(2), lambda b: b.__reduce_ex__(5), \
    lambda b: memoryview(b).tobytes(), lambda b: {bytes(b): 1}, lambda b: io.BytesIO(b).getvalue(), lambda b: struct.unpack("8s", b), lambda b: b"".join([b]), lambda b: b"%b" % b
kept("bytearray", B, *same, lambda b: b.copy(), lambda b: b.strip(), lambda b: b.replace(b"?", b""), lambda b: b.ljust(3), lambda b: b.removeprefix(b"?"),
     lambda b: b.translate(None), lambda b: b.expandtabs(), lambda b: b.zfill(2), lambda b: b.partition(b"?"), lambda b: b.rpartition(b"?"), lambda b: b.split(b"?"),
     lambda b: b.splitlines(True), lambda b: b.lower(), lambda b: bytes(b).lower(), lambda b: b"?".join([b, b]))
kept("array", lambda: array.array("H", b"abcdefgh"), *same, lambda b: b.tobytes(), lambda b: b.tolist())

for tc in "BHIQ":
    A = lambda: array.array(tc, b"abcdefgh" * 2); n = len(A())
    for name, op in {
        "reverse": lambda b: b.reverse(), "byteswap": lambda b: b.byteswap(), "a[i]": lambda b: b.__setitem__(1, 5), "step": lambda b: b.__setitem__(slice(None, None, 2), b[::-2]),
        "all": lambda b: b.__setitem__(slice(None), b[::-1]), "itself": lambda b: b.__setitem__(slice(None), b), "part": lambda b: b.__setitem__(slice(0, 1), b[1:2]),
        "nothing": lambda b: (b.extend([]), b.extend(b[:0]), b.fromlist([]), b.frombytes(b""), b.__iadd__(b[:0]), b.__imul__(1)), "append": lambda b: b.append(1), "*= 2": lambda b: b.__imul__(2),
        "longer": lambda b: b.__setitem__(slice(0, 1), b[:2]), "pop": lambda b: b.pop(), "readinto": lambda b: io.BytesIO(b"12345678").readinto(b),
    }.items(): look(f"{tc} {name}", A, op)

# the address alone, once the object that gave it is gone
b = bytearray(b"abcdefgh"); ad = addressof(c_ubyte.from_buffer(b)); c = bytes(b); d = b[:]; b[0] = 65; b.reverse(); memset(ad, 66, 1)
print(string_at(ad, 8), b, c, d)
a = array.array("I", [1, 2, 3]); ad, n = a.buffer_info(); c = copy.copy(a); a[0] = 7; a.reverse(); memset(ad, 0, 4); print(a, c, a.buffer_info() == (ad, n), string_at(ad, 12) == a.tobytes())

# BytesIO
for op in (lambda f: f.getvalue(), lambda f: f.read(), lambda f: f.__getstate__()[0], lambda f: copy.copy(f).getvalue(), lambda f: f.getbuffer().tobytes(), lambda f: f.readline(), lambda f: f.readlines()[0]):
    f = io.BytesIO(b"abcdefgh"); g = f.getbuffer(); x = (c_ubyte * 8).from_buffer(g); ad = addressof(x)
    v = op(f); x[0] = 65; g[1] = 66; memset(ad + 2, 67, 1); print(v, f.getvalue(), string_at(ad, 8), bytes(x), addressof(x) == ad)
    try: f.write(b"1")
    except BufferError as e: print(e)

# many of them
bs = [bytearray(b"%8d" % i) for i in range(2000)]; xs = [(c_ubyte * 8).from_buffer(b) for b in bs]; ads = [addressof(x) for x in xs]
cs = [bytes(b) for b in bs]
for b, ad in zip(bs, ads): b[0] = 65; memset(ad + 1, 66, 1)
print(all(bytes(b) == bytes(x) == string_at(ad, 8) == b"AB" + c[2:] and c == b"%8d" % i and addressof(x) == ad for i, (b, x, ad, c) in enumerate(zip(bs, xs, ads, cs))))
del x, xs; [b.append(1) for b in bs]; print(sum(map(len, bs)))
