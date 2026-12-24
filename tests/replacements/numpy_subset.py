"""What the replacement of NumPy (`PythonLib/src/numpy`) has, compared with NumPy itself: types of results, overflow, broadcasting, indices, views,
operations in place, empty arrays. `numpy_subset.out` is what CPython 3.12 prints with NumPy 2.5.5 from PyPI: a line for each case written here, and
for the random ones a digest of 25 lines (all of them with `-v`).

The replacement may refuse what NumPy accepts, but only with NotImplementedError: `tests/replacements.sh` counts these lines and compares all others."""
import hashlib
import math
import operator
import random
import sys
import warnings
import numpy as np

warnings.simplefilter("ignore")
verbose = "-v" in sys.argv
TYPES = [np.int8, np.int16, np.int32, np.int64, np.uint8, np.uint16, np.uint32, np.uint64]
INFO = {t: (0, 256 ** t(0).itemsize - 1) if t.__name__[0] == "u" else (-(256 ** t(0).itemsize) // 2, 256 ** t(0).itemsize // 2 - 1) for t in TYPES}


def name(t):
    return (t.__name__ if isinstance(t, type) else t.name).rstrip("_")


def show(x):
    if isinstance(x, np.ndarray):
        return f"{name(x.dtype)}{x.shape}{x.tolist()}"
    if isinstance(x, (tuple, list)):
        return f"{type(x).__name__}({', '.join(map(show, x))})"
    # elements of boolean arrays are Python's bool in the replacement
    return f"{name(type(x))}:{x}"


def result(f):
    try:
        return show(f())
    except NotImplementedError as e:
        return f"not implemented: {e}"
    except Exception as e:
        # NumPy has classes of its own below these
        kind = next(c for c in (IndexError, OverflowError, TypeError, ValueError, ZeroDivisionError, Exception) if isinstance(e, c))
        return f"{kind.__name__}"


class U(int):
    pass


class V(int):
    def __radd__(self, o):
        return "V.__radd__"


A = lambda v, t=None: np.array(v, dtype=t)
R = lambda *shape: np.arange(math.prod(shape)).reshape(shape)
i8, i16, i32, i64, u8, u16, u32, u64 = TYPES
EXPRESSIONS = """
A([300], u8)
A([i64(300)], u8)
A([1.7, -1.7], i64)
A([u8(1)])
A([u8(1), 2])
A([u8(1), i8(2)])
A([u8(1), i64(2)])
A([2**63])
A([2**63, -1])
A([2**64])
A([True, 2])
A([1, 2.5])
A([])
A([[], []])
A([[]], i64)
A([U(1), 2])
A((1, 2))
A(range(3))
A([[1, 2], [3, 4]], u8)
A([[1, 2], [3]])
A([[1, 2], 3])
A([1, [2]])
A([A([1, 2]), A([3, 4])])
A([A([1, 2], u8), [3, 4]])
A(A([300, 2]), u8)
A(5)
A("abc")
A([None])
A([True, False])
u8(300)
u8(-1)
u8(i64(300))
u8(True)
u8(U(3))
i64(2**63)
i64(-2**63)
u64(2**64)
i64(5.7)
i64("5")
i64(True)
i64()
u64(2**63) + 1
u64(5) + i64(3)
u8(200) + 100
u8(200) + 300
u8(200) + u8(100)
i64(5) + i32(3)
i32(5) + u32(3)
i64(5) + True
i64(5) + 0.5
i64(1) + U(2)
i64(1) + V(2)
u8(1) + U(300)
i64(2**63 - 1) + 1
i64(-2**63) - 1
i64(2**62) * 2
i64(2**62) * 4
i64(3037000500) * i64(3037000500)
u64(2**63) * 2
u64(3) - 5
u8(3) - 5
5 - u8(7)
i64(7) / i64(2)
i64(7) / 2
i64(7) / 0
i64(-7) / 0
i64(0) / 0
i64(2**53 + 1) / 1
i64(7) ** 2
i64(7) ** -1
i64(2) ** 64
i64(3) ** 41
u8(3) ** 5
2 ** i64(5)
i64(3) ** 0.5
u64(3) ** i64(2)
-u8(1)
-i64(-2**63)
abs(i8(-128))
~u8(1)
~i64(1)
+i8(-1)
divmod(i64(-7), 2)
divmod(7, i64(2))
i64(5) // 0
i64(5) % 0
i64(-7) // 2
i64(-7) % 2
i64(7) // -2
i64(7) % -2
i64(-2**63) // -1
i64(-2**63) % -1
i8(-128) // i8(-1)
u64(2**64 - 1) // 3
u64(2**64 - 1) % 10
i64(1) << 63
i64(1) << 64
i64(1) << -1
i64(-1) >> 64
i64(-1) >> -1
i64(-8) >> 1
u8(255) << 1
u8(255) >> 1
u8(255) >> 8
u8(3) << i64(9)
i64(6) & 3
i64(6) | u8(9)
i64(-6) ^ 3
i64(3) & 1.0
i64(1) + None
i64(1) == 1.0
i64(2**53 + 1) == 9007199254740992.0
i64(3) < u64(5)
i64(-1) < u64(5)
i64(3) >= 3
i64(3) != 3
i64(3) == None
i64(3) > float("nan")
hash(i64(3)) == hash(3)
round(i64(35), -1)
int(u64(2**64 - 1))
[10, 20, 30][i64(1)]
np.float64(7) // 2
np.float64(1.5) + 1
np.float64(1) / 0
np.float64(-7.5) % 2
-np.float64(1.5)
abs(np.float64(-1.5))
2 - np.float64(1.5)
A([1, 2], u8) + 300
A([1, 2], u8) - 3
A([1, 2], u8) + -1
A([1, 2], u8) + i64(300)
A([1, 2], u8) + A([1, 2], i8)
A([1, 2], u32) + A([1, 2], i32)
A([1, 2], u64) + A([1, 2], i64)
A([1, 2], u8) + A([1, 2], u16)
A([1, 2]) + V(3)
A([1, 2], u8) + U(3)
A([1, 2]) + [3, 4]
[3, 4] + A([1, 2])
A([1, 2]) + [1, 2, 3]
A([1, 2]) + None
A([1, 2]) + "a"
A([1, 2]) + True
A([1, 2]) + 0.5
A([1, 2]) * u64(3)
u8(3) * A([100, 2], u8)
i64(300) * A([100, 2], u8)
5 - A([1, 2], u8)
A([True, False]) + 1
A([True, False]) + A([True, True])
A([True, False]) * A([True, True])
A([True, False]) - A([True, True])
A([True, False]) // A([True, True])
A([True, False]) & True
A([True, False]) ^ A([True, True])
A([True, False]) + A([1, 2], u8)
~A([True, False])
-A([True])
A([1, 2]) / 2
A([1, -2, 0]) / 0
A([1, 2]) // 0
A([1, 2]) % 0
A([-2**63]) // -1
A([-128], i8) // -1
A([1, -1]) << 64
A([1, -1]) >> 64
A([1, -1]) << -1
A([1, 2], u8) << 9
A([2, 3]) ** 70
A([2, 3]) ** -1
A([2, 3]) ** A([1, -1])
A([2, 3]) ** 2.0
A([3, 4]) & 1.5
divmod(A([7, -8]), 3)
-A([1, -128], i8)
-A([1], u8)
abs(A([1, -128], i8))
~A([1, 2], u8)
A([200, 100], u8).sum()
A([[200, 100]], u8).sum(axis=0)
A([2**31 - 1] * 3, i32).sum()
A([2**63 - 1] * 3).sum()
A([2**64 - 1] * 3, u64).sum()
A([-5, -6], i8).sum()
A([True, True]).sum()
A([[True, True]]).sum(1)
A([], u8).sum()
A([]).sum()
A([1.5, 2.5]).sum()
A([0.1] * 200).sum()
A([1, 2]).sum(0)
A([[1, 2], [3, 4]]).sum(-1)
A([[1, 2], [3, 4]]).sum(2)
R(2, 3, 2).sum(1)
R(2, 3, 2).T.sum(0)
np.zeros((2, 0), i64).sum(0)
np.zeros((2, 0), i64).sum(1)
np.sum([1, 2, 3])
np.sum([[1, 2], [3, 4]], axis=0)
A([3, 4]).max()
A([3, 4], u8).min(0)
A([[1, 2], [3, 4]]).max(0)
A([]).max()
A([1.0, float("nan")]).max()
A([1, 2]).mean()
A([[1, 2], [3, 4]]).all()
A([0, 0]).any()
A([1, 2]) == None
A([1, 2]) == "a"
A([1, 2]) == A([1, 2, 3])
A([1, 2]) == [1, 3]
A([1, 2]) < 3.5
A([2**53 + 1]) == 9007199254740992.0
A([1, 2], u8) == 300
A([1, 2], u8) < 300
A([1, 2], u64) == A([1, -1])
A([1, 2]) < A([[1], [2]])
A([1, 2]) >= A([2, 1])
A([[1, 2], [3, 4]])[1, 1, 0]
A([[1, 2], [3, 4]])[[0, 1], [0, 1]]
A([[1, 2], [3, 4]])[[-1]]
A([[1, 2], [3, 4]])[0, [1, 0]]
R(2, 2, 2)[0, :, [1, 0]]
R(2, 2, 2)[[0, 1], :, 0]
R(2, 3, 4)[:, [0, 2], 1]
R(2, 3, 4)[:, [0, 2], 1:3]
R(2, 3, 4)[[0, 1], [0, 2]]
R(2, 3, 4)[[[0], [1]], [0, 2]]
R(2, 3, 4)[..., [0, 3]]
R(2, 3, 4)[1, ..., None]
R(2, 3, 4)[[0, 1], None, 1]
R(2, 3, 4)[[0, 1], [0, 1, 2]]
A([1, 2, 3])[True]
A([1, 2, 3])[[True, False]]
A([1, 2, 3])[[True, False, True]]
A([1, 2, 3])[None]
A([1, 2, 3])[1.0]
A([1, 2, 3])[[1.0]]
A([1, 2, 3])[[5]]
A([1, 2, 3])[[]]
A([1, 2, 3])[3]
A([1, 2, 3])[-4]
A([1, 2, 3])["a"]
A([1, 2, 3])[..., 0]
A([1, 2, 3])[()]
A(5)[()]
A(5)[...]
A(5)[0]
A([1, 2])[i64(1)]
A([1, 2])[A(1)]
A([1, 2, 3])[A([[0, 1], [1, 2]])]
A([1, 2, 3])[A([1, 2]) > 1]
R(2, 3)[1]
R(2, 3)[:, ::-1]
R(2, 3)[1, [True, False, True]]
R(2, 3)[A([True, False])]
R(2, 3)[A([[True, False, True], [False, False, True]])]
R(2, 3)[[0, 1], 1:]
R(2, 3)[..., 1:]
R(2, 3)[..., ...]
R(2, 3)[5:, 1]
R(6)[4:0:-2]
R(6)[::0]
R(6)[10:]
R(6)[-100:100:4]
R(6)[i64(1):u8(4)]
R(6)[2:1]
list(R(2, 2))
list(R(2).flat)
list(A([5], u8))
list(A(5))
len(A(5))
3 in R(2, 2)
9 in R(2, 2)
A([1, 2, 3]) @ A([1, 2])
A([[1, 2]]) @ A([[1, 2]])
A([[1, 2]]) @ A([[1], [2]])
A([2**31 - 1] * 3, i32) @ A([3, 3, 3], i32)
A([1, 2], u8) @ A([1, 2])
A([2**62, 2**62]) @ A([2, 3])
A([[1, 2], [3, 4]]) @ [1, 1]
[1, 1] @ A([[1, 2], [3, 4]])
A([[1, 2], [3, 4]]) @ 2
R(2, 3) @ R(3, 2)
R(2, 3) @ R(2, 3).T
A([True, False]) @ A([True, True])
A([1.5]) @ A([2])
R(2, 2, 2) @ A([1, 1])
np.dot(2, A([1, 2]))
np.dot([1, 2], [3, 4])
np.matmul([[1, 2], [3, 4]], [[1, 1], [1, 1]])
R(6).reshape(-2, -3)
R(6).reshape(4, -1)
R(6).reshape(-2)
R(6).reshape(-1, -1)
R(6).reshape(4)
R(6).reshape([2, 3])
R(6).reshape((2, -1))
R(6).reshape(i64(2), 3).shape
R(6).reshape(2.0, 3)
R(6).reshape(True, 6)
R(6).reshape()
R(6).reshape(())
R(6).reshape(1, 6, 1)
A([5]).reshape(())
R(0).reshape(0, -1)
R(0).reshape(-1, 3)
R(0).reshape(3, 0)
np.zeros((2, 0), i64) + np.zeros((2, 1), i64)
np.zeros((2, 0), i64)[1]
np.zeros((0,), i64) + 1
np.zeros((0,), i64) + np.zeros((0,), i64)
np.zeros((2, 0), i64).tolist()
R(3, 4) + R(4)
R(3, 4) + R(3)
R(3, 4) + R(3, 1)
R(3, 1) - R(4)
R(3, 1) * R(1, 4)
R(4) - R(3, 4)
R(2, 3, 4) % A([[2], [3], [5]])
A(5) + 1
A(5) + A([1, 2])
A([[1]]) + A([1, 2])
np.concatenate([A([1], u8), A([1])])
np.concatenate([A([1], u8), A([1], i8)])
np.concatenate([A([[1, 2]]), A([[1]])])
np.concatenate([A([1]), A([2])], axis=1)
np.concatenate([A([[1], [2]]), A([[3], [4]])], axis=1)
np.concatenate([A([[1], [2]]), A([[3], [4]])], axis=-1)
np.concatenate([A([[1], [2]]), A([[3], [4]])], axis=None)
np.concatenate([[1, 2], [3]])
np.concatenate([])
np.concatenate([A(1), A(2)])
np.concatenate([R(2, 2), R(2)])
np.concatenate([R(2, 2, 2), R(2, 1, 2)], axis=1)
np.frombuffer(b"\\1\\0\\2", u8)
np.frombuffer(b"\\1\\0\\2", u16)
np.frombuffer(b"\\1\\0\\2\\377", u16)
np.frombuffer(b"\\1\\0\\2\\377", i16)
A([0.5, -1.7, 0]).astype(bool)
A([0.5, -1.7]).astype(i8)
A([300, -1]).astype(u8)
A([300, -1]).astype(float)
A([1, 2]).astype("int8")
A([1, 2]).astype("u4")
A([True]).astype(i8)
np.full(2, 300, u8)
np.full(2, 1.5)
np.full(2, 7)
np.full((2, 2), u8(7))
np.full(2, True)
np.zeros(2)
np.zeros(3, u8)
np.zeros((2, 2), int)
np.zeros(-1)
np.ones((1, 2), bool)
np.eye(2, dtype=i64)
np.arange(3, dtype=u8)
np.arange(300, dtype=u8)
np.arange(1, 10, 3)
np.arange(5, 0, -2)
np.arange(3.5)
np.ones_like(A([1, 2], u8))
np.zeros_like([1, 2])
np.empty_like(A([1, 2], u8)).shape
np.array_equal([1, 2], [1, 2])
np.array_equal([1, 2], [1, 2, 3])
np.array_equal([1, 2], [1, 3])
A([1, 2], i16).tobytes()
A([-1, 2], i16).tobytes()
A([[1, 2], [3, 4]], u8).T.tobytes()
A([1.5]).tobytes()
A([True, False]).tobytes()
A([3]).item()
A([3, 4]).item()
A([3, 4]).item(1)
A([3, 4]).item(-1)
A([[3, 4]]).item(0, 1)
A([[3, 4]]).item(1)
int(A(5))
int(A([5]))
float(A(5))
bool(A([]))
bool(A([1, 2]))
bool(A([0]))
A([1, 2]).nbytes
A([1, 2], u8).size
R(2, 3, 4).T
R(2, 3).T.T
R(3).T
repr(A([1, 20]))
repr(A([1, 2], u8))
repr(A([[1, 2], [3, 4]], u8))
repr(R(2, 2, 2))
repr(R(40))
repr(R(3, 30))
repr(np.arange(30, dtype=u8))
repr(np.arange(24, dtype=u8))
repr(np.arange(25, dtype=np.uint16))
str(R(40))
str(R(3, 30))
str(A([1, 20]))
str(A([[1, 2], [3, 40]]))
repr(A([True, False]))
repr(A([1.0, 2.0]))
repr(A([1.5, 20.25]))
str(A([1.0, 20.5]))
repr(A([]))
repr(np.zeros((2, 0), i64))
repr(A(5))
repr(A([-1, 10]))
repr(u8(3))
str(u8(3))
repr(np.float64(1.5))
""".strip().split("\n")
STATEMENTS = """
a = R(6); b = a[1:3]; b[0] = 9
a = R(6); b = a[4:0:-2]; b[1] = 9
a = R(6); b = a[1:5][1:3]; b[:] = 7
a = R(6); b = a[[0, 1]]; b[0] = 9
a = R(6); b = a[a > 2]; b[0] = 9
a = R(2, 3); b = a[1]; b[0] = 9
a = R(2, 3); b = a[:, 1]; b[0] = 9
a = R(2, 3); b = a[0, [1, 2]]; b[0] = 9
a = R(2, 3); b = a.T; b[0, 1] = 9
a = R(8); b = a[::2].reshape(2, 2); b[0, 0] = 9
a = R(8); b = a[::2].ravel(); b[0] = 9
a = R(8); b = a[2:6].ravel(); b[0] = 9
a = R(8); b = a.ravel(); b[0] = 9
a = R(3, 4); b = a[:, :2].reshape(-1); b[0] = 9
a = R(3, 4); b = a[:, :2].reshape(3, 2, 1); b[0, 0, 0] = 9
a = R(3, 4); b = a.T.reshape(-1); b[0] = 9
a = R(3, 4); b = a.T.reshape(4, 3); b[0, 0] = 9
a = R(3, 4); b = a[::2].reshape(2, 2, 2); b[0, 0, 0] = 9
a = R(3, 4); b = a[::2].reshape(4, 2); b[0, 0] = 9
a = R(3, 4); b = a[::2].reshape(8); b[0] = 9
a = R(3, 4); b = a[1:].reshape(-1); b[0] = 9
a = R(3, 4); b = a[:, 1:2].reshape(-1); b[0] = 9
a = R(3, 4); b = a[:, ::2].reshape(3, 1, 2); b[0, 0, 0] = 9
a = R(3, 4); b = a[:, ::2].reshape(6, 1); b[0, 0] = 9
a = R(4); b = np.asarray(a); b[0] = 9
a = R(4); b = np.asarray(a, i32); b[0] = 9
a = R(4); b = np.array(a); b[0] = 9
a = R(4); b = a.copy(); b[0] = 9
a = R(4); b = a.reshape(4); b[0] = 9
a = R(4); b = a.flatten(); b[0] = 9
a = R(4); b = a.astype(i64); b[0] = 9
a = R(4); b = +a; b[0] = 9
a = R(4); b = a[...]; b[0] = 9
a = R(4); b = a[None]; b[0, 0] = 9
a = A([1, 2], u8); a[0] = 300
a = A([1, 2], u8); a[0] = -1
a = A([1, 2], u8); a[0] = i64(300)
a = A([1, 2], u8); a[:] = 300
a = A([1, 2], u8); a[:] = [300, 1]
a = A([1, 2], u8); a[:] = A([300, 1])
a = A([1, 2]); a[0] = 1.7
a = A([1, 2]); a[:] = 1.7
a = A([1, 2]); a[:] = [1.7, 2.9]
a = A([1, 2]); a[0] = True
a = A([1, 2]); a[0] = "x"
a = A([1, 2]); a[0] = None
a = A([1, 2]); a[0] = [1, 2]
a = A([1, 2]); a[5] = 1
a = A([1.5, 2]); a[0] = 7
a = A([True, False]); a[0] = 7
a = A([1, 2], u8); a += A([1, 2])
a = A([1, 2], u8); a += 300
a = A([1, 2], u8); a += 255
a = A([1, 2], i32); a += A([2**40, 2])
a = A([1, 2], i32); a += A([2, 2], u64)
a = A([1, 2], i32); a += A([2, 2], u32)
a = A([1, 2]); a += 0.5
a = A([1, 2]); a /= 2
a = A([1.0, 2]); a /= 2
a = A([1, 2]); a += A([[1, 2], [3, 4]])
a = A([[1, 2], [3, 4]]); a += A([1, 2])
a = R(6); b = a[1:4]; b += 10
a = R(6); b = a; a += 1
a = R(6); b = a; a = a + 1
a = R(6); a[1:] += a[:-1]
a = R(6); a[1:] = a[:-1]
a = R(6); a[:-1] = a[1:]
a = R(6); a[::-1] = a
a = R(6); a[:] = a[::-1]
a = R(2, 2); a[:] = a.T
a = R(2, 2); a += a.T
a = R(6); a[[0, 0, 1]] += 1
a = R(6); a[a > 3] = 0
a = R(6); a[[4, 1]] = [8, 9]
a = R(6); a[2:2] = 5
a = A([True, False]); a += 1
a = A([True, False]); a |= A([True, True])
a = np.zeros(2); a += A([1, 2])
a = R(3); b = a; a **= 2
a = R(3); b = a; a //= 2; a %= 2; a <<= 3; a |= 1; a ^= 2; a &= 11; a >>= 1; a -= 4; a *= 3
a = R(3); a[:] = [1, 2]
a = R(3); a[:] = [5]
a = A([-2**63, 1]); a -= 1
a = A([2**32 - 1, 1], u32); a += 1
a = A([2**32 - 1, 1], u32); a *= A([2**32 - 1, 5], u32)
a = R(2, 2); a[0] = [7, 8]
a = R(2, 2); a[:, 1] = 5
a = R(2, 2); a[1, ...] = [[3, 4]]
a = R(2, 2); a[1, ...] = A([[3, 4]])
a = R(2, 2); a[[0, 1], [1, 0]] = [8, 9]
a = R(2, 2); b = a[0]; a[:] = 5
a = R(4); a.fill(3)
a = np.arange(4, dtype=u8); a.fill(300)
a = R(3); a[1] = A(7)
a = R(3); a[1] = A([7])
""".strip().split("\n")

for e in EXPRESSIONS:
    print(e, "=>", result(lambda: eval(e)))
for s in STATEMENTS:
    d = dict(globals())
    d.pop("b", None)
    try:
        exec(s, d)
        r = "done"
    except NotImplementedError as e:
        r = "not implemented"
    except Exception as e:
        r = next(c for c in (IndexError, OverflowError, TypeError, ValueError, Exception) if isinstance(e, c)).__name__
    print(s, "=>", r, *(f"{k} = {show(d[k])}" for k in "ab" if k in d))

# random operations on a few arrays that are often views of one another
OPS = ["add", "sub", "mul", "and_", "or_", "xor", "mod", "floordiv", "lshift", "rshift"]
IN_PLACE = ["iadd", "isub", "imul", "iand", "ior", "ixor", "imod", "ifloordiv", "ilshift", "irshift"]


def number(r, t):
    lo, hi = INFO[t]
    return r.choice([0, 1, 2, 3, 7, lo, hi, hi - 1, r.randint(max(lo, -9), 9), r.randint(lo, hi)])


def new(r):
    t = r.choice(TYPES)
    shape = r.choice([(1,), (3,), (4,), (8,), (0,), (2, 4), (4, 2), (1, 4), (4, 1), (2, 2, 2), (3, 0)])
    n = 1
    for k in shape:
        n *= k
    return A([number(r, t) for _ in range(n)], t).reshape(shape)


def part(r, n):
    k = r.randrange(6)
    if k == 0:
        return r.randrange(-n, n) if n else slice(None)
    if k == 1:
        return slice(None)
    return slice(r.choice([None, *range(-3, 9)]), r.choice([None, *range(-3, 9)]), r.choice([None, 1, 2, 3, -1, -2]))


def step(r, arrays):
    a, k = r.choice(arrays), r.randrange(12)
    if k < 4:
        b = r.choice([number(r, r.choice(TYPES)), r.choice(TYPES)(5), r.choice(arrays), r.choice(arrays), r.choice(arrays)])
        f = r.choice(OPS)
        return f, (lambda: getattr(operator, f)(a, b)) if r.random() < .7 else (lambda: getattr(operator, f)(b, a))
    if k == 4:
        b, f = r.choice([r.choice(arrays), number(r, r.choice(TYPES))]), r.choice(IN_PLACE)
        return f, lambda: getattr(operator, f)(a, b)
    if k in (5, 6):
        key = tuple(part(r, n) for n in a.shape[:r.randint(1, len(a.shape) or 1)]) or ...
        return f"get {key}", lambda: a[key]
    if k == 7:
        key = tuple(part(r, n) for n in a.shape[:r.randint(1, len(a.shape) or 1)]) or ...
        v = r.choice([number(r, r.choice(TYPES)), r.choice(arrays)])

        def put():
            a[key] = v
            return a
        return f"set {key}", put
    if k == 8:
        shape = r.choice([(-1,), (2, -1), (-1, 4), (4,), (8,), (2, 2, 2), (4, 2), (1, -1), (0, 3), (3, -1)])
        return f"reshape {shape}", lambda: a.reshape(shape)
    if k == 9:
        axis = r.choice([None, 0, -1, 1])
        return f"sum {axis}", lambda: a.sum(axis)
    if k == 10:
        f = r.choice(["T", "ravel", "flatten", "copy", "neg", "abs", "max", "min"])
        return f, lambda: a.T if f == "T" else -a if f == "neg" else abs(a) if f == "abs" else getattr(a, f)()
    b, f = r.choice(arrays), r.choice(["eq", "lt", "ge"])
    return f, lambda: getattr(operator, f)(a, b)


def digest(lines, seed, first):
    if verbose:
        print(*lines, sep="\n")
    else:
        print(f"random {seed}, from {first}:", hashlib.sha256("\n".join(lines).encode()).hexdigest()[:16])


def many(seed, count):
    r = random.Random(seed)
    arrays = [new(r) for _ in range(8)]
    lines = []
    for i in range(count):
        if i % 100 == 0:
            arrays = [new(r) for _ in range(8)]
        what, f = step(r, arrays)
        kept = []
        def run():
            kept.append(f())
            return kept[0]
        lines.append(f"{seed}.{i} {what} => {result(run)}")
        # one result out of two takes the place of an array: views of views come of it
        if kept and isinstance(kept[0], np.ndarray) and name(kept[0].dtype) not in ("bool", "float64") and kept[0].size <= 64 and r.random() < .5:
            arrays[r.randrange(8)] = kept[0]
        if i % 100 == 99:
            lines.append(" ".join(map(show, arrays)))
        if i % 25 == 24:
            digest(lines, seed, i - 24)
            lines = []


for seed in range(int(sys.argv[1]) if sys.argv[1:] and sys.argv[1].isdigit() else 8):
    many(seed, 500)
