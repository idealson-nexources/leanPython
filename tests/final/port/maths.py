# The functions of math and cmath, bit for bit, on edges and on numbers drawn at random.
import cmath, math, random, struct
random.seed(5); inf, nan = math.inf, math.nan
E = [0.0, -0.0, 1.0, -1.0, .5, -.5, 1.5, -1.5, 2.0, 3.0, -2.0, -3.0, 1e-300, -1e-300, 5e-324, -5e-324, 1e-20, -1e-20, 1e300, -1e300, 171.6, 171.7, -171.5, -200.5, 1e15 + .5, -1e15 - .5, 26.0, 28.0, 30.0, -30.0, inf, -inf, nan, 710.0, -745.2]
R = [random.uniform(-200, 200) for _ in range(3000)] + [random.uniform(-6, 6) for _ in range(3000)] + [struct.unpack("d", random.randbytes(8))[0] for _ in range(3000)]
def r(f, *a):
    try: v = f(*a)
    except (ValueError, OverflowError) as e: return f"{type(e).__name__}: {e}"
    return v.hex() if isinstance(v, float) else repr(v)
import hashlib
for n in "gamma lgamma erf erfc exp exp2 expm1 log log1p log2 log10 sqrt cbrt sin cos tan asin acos atan sinh cosh tanh asinh acosh atanh floor ceil trunc fabs frexp modf ulp degrees radians".split():
    f = getattr(math, n); e = [r(f, x) for x in E]; print(n, e); a = [r(f, x) for x in R]
    print(n, hashlib.md5(repr(a).encode()).hexdigest(), a[::700])
for n in "atan2 pow fmod remainder copysign hypot nextafter dist".split():
    f = getattr(math, n)
    if n == "dist": f = lambda a, b: math.dist((a, 1.0), (b, 2.0))
    print(n, [r(f, a, b) for a in E[::3] for b in E[::2]]); a = [r(f, x, y) for x, y in zip(R, R[1:])]; print(n, hashlib.md5(repr(a).encode()).hexdigest(), a[::900])
for n in "exp log log10 sqrt sin cos tan asin acos atan sinh cosh tanh asinh acosh atanh phase polar".split():
    f = getattr(cmath, n); a = [r(f, complex(x, y)) for x, y in zip(R[3000:4500], R[3001:])]; print("c", n, hashlib.md5(repr(a).encode()).hexdigest(), [r(f, complex(x, y)) for x in E[::4] for y in E[1::5]])
