import array
import copy
import ctypes
import io
import pickle
from held import *

text = b"abcdefgh"
def content(b): return b.getvalue() if isinstance(b, io.BytesIO) else memoryview(b).tobytes()
def holds(name, make, target=lambda b: b):
    b = make(); t = target(b); n = hold(t); at = place(n)
    # a value made before a change of C does not change with it
    kept = [content(b), bytes(t)]
    if not isinstance(b, io.BytesIO): kept += [b[:], copy.copy(b), pickle.loads(pickle.dumps(b)), b * 1, b + b[:0], bytearray(b)]
    else: kept += [b.getvalue(), b.read(), b.__getstate__()[0]]
    if isinstance(b, bytearray): kept += [b.copy(), b.strip(), b.replace(b"?", b""), b.ljust(3), b.removeprefix(b"?"), b.translate(None), b.expandtabs(), b.zfill(2), bytes(b).join([b]), {bytes(b): 1}, b.partition(b"?"), b.split(b"?")]
    if isinstance(b, array.array): kept += [b.tobytes(), b.__reduce_ex__(3)[1]]
    before = [repr(x) for x in kept]
    for i in range(8): put(n, i, 65 + i)
    print(name, [repr(x) for x in kept] == before, content(b), bytes(t) == see(n), place(n) == at)
    # both see what the other wrote
    v = memoryview(t).cast("B")
    for i in range(8):
        k = bytes(v); v[i] = 48 + i; put(n, 7 - i, 97 + i)
        if bytes(v) != see(n) or content(b) != see(n): print("not the same", i, bytes(v), see(n), content(b))
    print(name, see(n), v.tolist() == list(see(n)))
    v[2:4] = b"--"; put(n, 0, 33); print(name, see(n), content(b))
    v[::2] = b"1234"; put(n, 1, 34); print(name, see(n), content(b))
    v[:] = v[::-1]; put(n, 7, 35); print(name, see(n), content(b))
    if hasattr(b, "reverse"):
        b.reverse(); print(name, see(n), content(b)); put(n, 0, 36); print(content(b)); b.reverse()
        b[:] = b[:]; b[:] = b; b *= 1; b += b[:0]; b.extend(b[:0]); put(n, 0, 37); print(name, see(n), content(b))
        b[::2] = b[::-2]; b[1:3] = b[2:4]; b[::-1] = b[:]; print(name, see(n), content(b))
    if hasattr(b, "byteswap"): b.byteswap(); print(name, see(n), content(b)); b.frombytes(b""); b.fromlist([])
    if isinstance(b, bytearray):
        # the code that a method runs changes the bytes
        class I:
            def __index__(self): b[1] ^= 1; return 0
        def items():
            for i in range(3): b[2] ^= 1; yield b"."
        b.find(b"a", I()); b.join(items()); b[I():2]; b[I()] = 7
        put(n, 5, 38); print(name, see(n), content(b))
    x = (ctypes.c_ubyte * 8).from_buffer(t); p = ctypes.pointer(x); print(ctypes.addressof(x) == at)
    x[0] = 40; k = content(b); put(n, 1, 41); v[2] = 42; p.contents[3] = 43; print(p.contents[0:4], bytes(x) == see(n) == content(b), ctypes.addressof(x) == at)
    v[4] = 44; print(ctypes.string_at(at, 8) == see(n) == content(b)); v[5] = 45; print(p[0][5], p.contents[5], k != content(b))
    for f in (lambda: b.append(1), lambda: b.clear(), lambda: b.truncate(0), lambda: b.pop(), lambda: b.close()):
        try: f()
        except (BufferError, AttributeError) as e: print(type(e).__name__, end=" ")
    print()
    del x, p; v.release(); drop()
    k = content(b); kept = bytes(memoryview(t))
    if t is not b: t.release()
    if hasattr(b, "append"): b.append(1); print(len(b), k == kept)
    else: b.truncate(3); print(b.getvalue() == k[:3])
holds("bytearray", lambda: bytearray(text))
holds("array", lambda: array.array("B", text))
holds("array H", lambda: array.array("H", text))
holds("BytesIO", lambda: io.BytesIO(text), lambda b: b.getbuffer())

# many at once, held twice, given back in another order
bs = [bytearray(text) for _ in range(30)]
for b in bs + bs: hold(b)
for i, b in enumerate(bs): b[0] = i; put(i + 30, 1, i); b[2] = i
print(all(see(i) == see(i + 30) == bytes(b) and b[:3] == bytes([i] * 3) for i, b in enumerate(bs)))
drop()
for b in bs: b.append(1)
print(sum(map(len, bs)))
