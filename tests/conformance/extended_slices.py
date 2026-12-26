def show(f):
    try: print(f())
    except Exception as e: print(type(e).__name__, e)
def st(mk, s, v, dele=False):
    def f():
        d = mk(range(10)); m = d
        if dele: del d[s]
        else: d[s] = v
        return d
    return f
import array
for mk in list, bytearray, (lambda r: array.array("i", r)):
    for s in slice(None, None, 2), slice(None, None, -1), slice(8, 1, -3), slice(1, 9, 4), slice(5, 2, 2), slice(20, None, 2), slice(None, None, 100), slice(-1, None, -100), slice(2, 7), slice(7, 2):
        show(st(mk, s, None, True))
        for n in 0, 1, 2, 3, 5, 10:
            v = mk(range(100, 100 + n)); show(st(mk, s, v))
            if mk is list: show(st(mk, s, iter(v)))
l = [1, 2, 3, 4]; l[::-1] = l; print(l); l[::2] = l[1::2]; print(l); l[::-2] = l[:2]; print(l)
b = bytearray(b"abcd"); b[::-1] = b; print(b); b[::2] = b[1::2]; print(b)
m = memoryview(b); b[::2] = b"zz"; print(bytes(m)); show(lambda: b.__setitem__(slice(None, None, 2), b"")); show(lambda: b.__delitem__(slice(None, None, 2))); m[::2] = b"yx"; print(b, bytes(m)); m.release(); del b[::2]; print(b)
class Loud:
    def __init__(s, n): s.n = n
    def __del__(s): print("del", s.n)
l = [Loud(i) for i in range(5)]; l[::2] = [0, 0, 0]; print(len(l)); del l[1::2]; print(l)
# millions of elements: no recursion, no copy of the whole for each assignment
N = 3_000_000
l = [1] * N; l[::2] = [0] * (N // 2); print(sum(l)); del l[::2]; print(len(l), sum(l)); l[::-1] = l; print(len(l))
b = bytearray(b"\1") * N
for p in range(3, 1000, 2): b[p * p:N:p + p] = bytes(len(range(p * p, N, p + p)))
print(sum(b)); del b[::3]; print(len(b))
a = array.array("i", [1]) * N; a[::2] = array.array("i", [2]) * (N // 2); print(sum(a[::2]), len(a[1::2])); del a[::3]; print(len(a))
print(len(("é " * N).split()), len(("é " * N).rsplit(None, 5)), len(("é " * 200000).encode("utf-7").decode("utf-7")))
