"""Mathematical functions implemented on top of the native ones."""


def prod(iterable, *, start=1):
    for x in iterable:
        start = start * x
    return start


def isclose(a, b, *, rel_tol=1e-09, abs_tol=0.0):
    if rel_tol < 0 or abs_tol < 0:
        raise ValueError("tolerances must be non-negative")
    if a == b:
        return True
    if isinf(a) or isinf(b):
        return False
    d = abs(b - a)
    return d <= abs(rel_tol * b) or d <= abs(rel_tol * a) or d <= abs_tol


def dist(p, q):
    p, q = tuple(p), tuple(q)
    if len(p) != len(q):
        raise ValueError("both points must have the same number of dimensions")
    return hypot(*(a - b for a, b in zip(p, q)))


def sumprod(p, q):
    return sum(a * b for a, b in zip(p, q, strict=True))


def erf(x):
    # Taylor series near zero, continued fraction of erfc in the tails
    x = float(x)
    if abs(x) < 2.5:
        t = s = x
        n = 0
        while abs(t) > 1e-17 * abs(s) and n < 200:
            n += 1
            t *= -x * x / n
            s += t / (2 * n + 1)
        return 2 / sqrt(pi) * s
    return copysign(1.0 - _erfc_tail(abs(x)), x)


def _erfc_tail(x):
    if x > 27:
        return 0.0
    f = 0.0
    for k in range(80, 0, -1):
        f = k / 2 / (x + f)
    return exp(-x * x) / sqrt(pi) / (x + f)


def erfc(x):
    return 1.0 - erf(x) if x < 2.5 else _erfc_tail(float(x))
