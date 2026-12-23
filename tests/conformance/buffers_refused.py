# every function that takes a buffer, given views that are strided, reversed, empty, of several dimensions, read-only…
import sys, io, os, socket, zlib, bz2, lzma, binascii, struct, hashlib, hmac, base64, array, codecs, marshal, pickle, re, mmap, tempfile, ssl, ctypes, unicodedata, json, select, operator, audioop, warnings
A, B = socket.socketpair(); tf = tempfile.TemporaryFile(); raw = io.FileIO(os.dup(tf.fileno()), "r+"); rw = open(os.devnull, "wb"); r_, w_ = os.pipe(); os.set_blocking(r_, False); B.settimeout(0.2); mm = mmap.mmap(-1, 64)
def upd(o):
    def f(v): return o.update(v)
    return f
def bio(v): b = io.BytesIO(); n = b.write(v); return n, b.getvalue()
def bufw(v): b = io.BytesIO(); w = io.BufferedWriter(b); n = w.write(v); w.flush(); return n, b.getvalue()
def ba(f):
    def g(v): x = bytearray(b"0123456789"); r = f(x, v); return r, x
    return g
def setsl(x, v): x[1:3] = v
def setext(x, v): x[::2] = v
def iadd(x, v): x += v; return x
def mset(v): x = memoryview(bytearray(24)); x[:v.nbytes] = v; return x.tobytes()
def arr(v): a = array.array("b"); a.frombytes(v); return a
def mmw(v): mm.seek(0); return mm.write(v), mm[:24]
def mms(v): mm[0:24] = v; return mm[:24]
def into(name):
    def f(v):
        global A
        if name == "readinto": return io.BytesIO(b"abcdefghijklmnopqrstuvwxyz").readinto(v), bytes(memoryview(v))
        if name == "fileinto": raw.seek(0); raw.write(b"q" * 40); raw.seek(0); return raw.readinto(v), bytes(memoryview(v))
        if name == "bufinto": return io.BufferedReader(io.BytesIO(b"abcdefghijklmnopqrstuvwxyz")).readinto(v), bytes(memoryview(v))
        if name == "recv": A.send(b"z" * 30); n = None
        try: n = B.recv_into(v)
        finally:
            B.setblocking(False)
            try: B.recv(100)
            except BlockingIOError: pass
            B.settimeout(0.2)
        return n, bytes(memoryview(v))
    f.__name__ = name
    return f
F = {
 "sha256": lambda v: hashlib.sha256(v).hexdigest()[:8], "md5upd": lambda v: upd(hashlib.md5())(v), "blake2key": lambda v: hashlib.blake2b(b"", key=v).hexdigest()[:8], "hmac": lambda v: hmac.new(b"k", v, "sha256").hexdigest()[:8], "hmackey": lambda v: hmac.digest(v, b"m", "sha256")[:4], "cmp": lambda v: hmac.compare_digest(v, bytes(24)), "pbkdf2": lambda v: hashlib.pbkdf2_hmac("sha256", v, b"s", 1)[:4], "scrypt": lambda v: hashlib.scrypt(v, salt=b"s", n=2, r=1, p=1)[:4],
 "crc32": zlib.crc32, "adler": zlib.adler32, "compress": lambda v: zlib.decompress(zlib.compress(v)), "decompress": zlib.decompress, "cobj": lambda v: len(zlib.compressobj().compress(v)), "bz2": lambda v: bz2.decompress(bz2.compress(v)), "lzma": lambda v: lzma.decompress(lzma.compress(v)), "zdict": lambda v: len(zlib.compressobj(zdict=v).flush()), "bcrc": binascii.crc32, "hexlify": binascii.hexlify, "b2a": binascii.b2a_base64, "a2b": binascii.a2b_base64, "unhex": binascii.unhexlify, "crchqx": lambda v: binascii.crc_hqx(v, 0), "b64": base64.b64encode, "b85": base64.b85encode, "b32": base64.b32encode, "qp": binascii.b2a_qp, "uu": lambda v: binascii.b2a_uu(v),
 "send": lambda v: (A.send(v), B.recv(100)), "sendall": lambda v: (A.sendall(v), B.recv(100)), "sendmsg": lambda v: (A.sendmsg([v]), B.recv(100)), "raww": lambda v: raw.write(v), "openw": lambda v: rw.write(v), "oswrite": lambda v: (os.write(w_, v), os.read(r_, 100)), "writev": lambda v: (os.writev(w_, [v]), os.read(r_, 100)), "bytesio": bio, "bytesioinit": lambda v: io.BytesIO(v).getvalue(), "bufw": bufw, "pwrite": lambda v: os.pwrite(tf.fileno(), v, 0),
 "frombytes": lambda v: int.from_bytes(v, "big"), "join": lambda v: b"-".join([v, b"x"]), "joinba": lambda v: bytearray(b"-").join([b"x", v]), "bytes": bytes, "bytearray": bytearray, "add": lambda v: b"ab" + v, "baadd": lambda v: bytearray(b"ab") + v, "radd": lambda v: v + b"ab", "eq": lambda v: b"ab" == v, "lt": lambda v: b"ab" < v, "baeq": lambda v: bytearray(b"ab") == v, "find": lambda v: b"abc".find(v), "in": lambda v: v in b"abc", "startswith": lambda v: b"abc".startswith(v), "split": lambda v: b"abc".split(v), "strip": lambda v: b"abc".strip(v), "replace": lambda v: b"abc".replace(v, b""), "count": lambda v: b"abc".count(v), "partition": lambda v: b"abc".partition(v), "translate": lambda v: b"abc".translate(None, v), "removeprefix": lambda v: b"abc".removeprefix(v), "maketrans": lambda v: len(bytes.maketrans(v, v)), "center": lambda v: b"a".center(5, v),
 "extend": ba(bytearray.extend), "iadd": ba(iadd), "setsl": ba(setsl), "setext": ba(setext), "mset": mset, "array": arr, "arrinit": lambda v: array.array("b", v), "arrinitB": lambda v: array.array("B", bytes(v)),
 "unpack": lambda v: struct.unpack("4b", v), "unpackfrom": lambda v: struct.unpack_from("2b", v), "iterunpack": lambda v: list(struct.iter_unpack("b", v))[:3], "packs": lambda v: struct.pack("4s", v), "packinto": lambda v: struct.pack_into("2b", v, 0, 1, 2),
 "str": lambda v: str(v, "latin-1"), "decode": lambda v: codecs.decode(v, "latin-1"), "utf8": lambda v: codecs.utf_8_decode(v), "inc": lambda v: codecs.getincrementaldecoder("utf-8")().decode(v), "marshal": marshal.loads, "marshald": lambda v: marshal.loads(marshal.dumps(v)), "pickle": pickle.loads, "pbuf": lambda v: bytes(pickle.PickleBuffer(v)), "pbufraw": lambda v: bytes(pickle.PickleBuffer(v).raw()), "p5": lambda v: len(pickle.dumps(pickle.PickleBuffer(v), 5)), "re": lambda v: re.match(b".", v), "resub": lambda v: re.sub(b"\x01", b"-", v), "int": int, "float": float, "complex": complex, "eval": eval, "exec": exec, "compile": lambda v: compile(v, "f", "eval"), "json": json.loads,
 "mmw": mmw, "mms": mms, "mmfind": lambda v: mm.find(v), "ctypes": lambda v: (ctypes.c_char * 4).from_buffer(v).raw, "ctypescopy": lambda v: (ctypes.c_char * 4).from_buffer_copy(v).raw, "cchar": lambda v: ctypes.c_char_p(v), "aton": lambda v: socket.inet_ntoa(v), "ntop": lambda v: socket.inet_ntop(socket.AF_INET, v), "connect": lambda v: A.sendto(v, "x"), "bio": lambda v: (lambda b: (b.write(v), b.read()))(ssl.MemoryBIO()), "rand": lambda v: ssl.RAND_add(v, 0.0), "mvhash": lambda v: hash(memoryview(v)) == hash(memoryview(v).tobytes()), "mvhex": lambda v: memoryview(v).hex(), "mveq": lambda v: memoryview(v) == memoryview(v).tolist(), "fromhex": lambda v: bytes.fromhex(v), "audio": lambda v: audioop.max(v, 1), "fspath": lambda v: os.path.exists(v), "bmod": lambda v: b"%s" % v, "bmodb": lambda v: b"%b|" % (v,), "sset": lambda v: A.setsockopt(socket.SOL_SOCKET, socket.SO_RCVTIMEO, v), "print": lambda v: sys.stdout.write(v), "strmod": lambda v: len("%s" % bytes(v)),
 "readinto": into("readinto"), "fileinto": into("fileinto"), "bufinto": into("bufinto"), "recv": into("recv"),
}
def values():
    b = bytearray(range(24)); m = memoryview(b)
    yield "strided", m[::2]; yield "reversed", m[::-1]; yield "2d", m.cast("B", (4, 6)); yield "2dstep", m.cast("B", (4, 6))[::2]; yield "int", m.cast("i"); yield "intstep", m.cast("i")[::2]; yield "ro", m.toreadonly(); yield "rostep", m.toreadonly()[::3]; yield "0d", m[:4].cast("i", ()); yield "one", m[5:6][::2]; yield "empty", m[3:3][::2]; yield "char", m[:4].cast("c")
warnings.simplefilter("ignore")
for f in F:
    for n, v in values():
        try: r = F[f](v)
        except Exception as e: r = f"{type(e).__name__}: {e}"
        r = repr(r)
        if " at 0x" in r: r = "object"
        print(f, n, r[:150], flush=True)

# `+=` and `*=` on a sequence ask the number methods of the other operand first
class R:
    def __radd__(s, o): return "radd"
    def __rmul__(s, o): return "rmul"
class N(R):
    def __radd__(s, o): return NotImplemented
    def __rmul__(s, o): return NotImplemented
    def __iter__(s): return iter([7])
    def __index__(s): return 2
class I:
    def __index__(s): return 2
class LS(list): pass
for a in [1], bytearray(b"a"):
    for b in R(), N(), I(), LS([5]), (3,), 2, b"q":
        for op in operator.iadd, operator.imul:
            try: print(op.__name__, op(a[:], b))
            except Exception as e: print(op.__name__, type(e).__name__, e)
