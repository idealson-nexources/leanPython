# hashes, checksums and slices of buffers with several dimensions
import hashlib, array, zlib, binascii
m = memoryview(bytes(range(24)))
c = m.cast("B", (4, 6)); s = c[::2]; r = c[::-1]; i = m.cast("i", (2, 3))[1:]
print(s.shape, s.strides, s.tolist(), s.contiguous, s.nbytes, s.tobytes()); print(r[1, 0], r.tolist()[0], r.tobytes()[:7]); print(i.tolist(), i[0, 1], i.c_contiguous, i == m.cast("i", (2, 3))[1:], len(c[3:1]), c[3:1].tolist())
def show(f, v):
    try: return f(v)
    except Exception as e: return f"{type(e).__name__}: {e}"
for v in c, m.cast("i", (2, 3)), s, m[::2], m.cast("d"), array.array("i", [1, 2]), "s", 3:
    for f in (lambda v: hashlib.sha256(v).hexdigest()[:6], lambda v: hashlib.blake2b(v).hexdigest()[:6], lambda v: hashlib.sha3_256(v).hexdigest()[:6], lambda v: hashlib.new("md5", v).hexdigest()[:6], zlib.crc32, binascii.hexlify): print(show(f, v))
try: c[0:1] = b"abcdef"
except (NotImplementedError, TypeError) as e: print(type(e).__name__, e)
try: c[0:1, 0:1]
except NotImplementedError as e: print(e)
