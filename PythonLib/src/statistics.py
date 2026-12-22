"""Basic statistics."""
import math
from fractions import Fraction
from decimal import Decimal
from collections import Counter


class StatisticsError(ValueError):
    pass


def _exact(data):
    data = list(data)
    T = int
    tot = Fraction(0)
    for x in data:
        if isinstance(x, float):
            T = float
        elif isinstance(x, (Fraction, Decimal)) and T is not float:
            T = type(x)
        tot += Fraction(x)
    return data, T, tot


def _back(v, T):
    if T is int and v.denominator == 1:
        return v.numerator
    if T is Fraction:
        return v
    if T is Decimal:
        return Decimal(v.numerator) / Decimal(v.denominator)
    return v.numerator / v.denominator


def mean(data):
    data, T, tot = _exact(data)
    if not data:
        raise StatisticsError("mean requires at least one data point")
    return _back(tot / len(data), T)


def fmean(data, weights=None):
    data = list(map(float, data))
    if weights is not None:
        weights = list(weights)
        return math.fsum(a * b for a, b in zip(data, weights)) / math.fsum(weights)
    if not data:
        raise StatisticsError("fmean requires at least one data point")
    return math.fsum(data) / len(data)


def geometric_mean(data):
    return math.exp(fmean(map(math.log, data)))


def harmonic_mean(data, weights=None):
    data = list(data)
    if not data:
        raise StatisticsError("harmonic_mean requires at least one data point")
    if any(x == 0 for x in data):
        return 0
    T = _exact(data)[1]
    return _back(len(data) / sum(1 / Fraction(x) for x in data), T)


def median(data):
    data = sorted(data)
    n = len(data)
    if not n:
        raise StatisticsError("no median for empty data")
    return data[n // 2] if n % 2 else (data[n // 2 - 1] + data[n // 2]) / 2


def median_low(data):
    data = sorted(data)
    if not data:
        raise StatisticsError("no median for empty data")
    return data[(len(data) - 1) // 2]


def median_high(data):
    data = sorted(data)
    if not data:
        raise StatisticsError("no median for empty data")
    return data[len(data) // 2]


def mode(data):
    c = Counter(iter(data)).most_common(1)
    if not c:
        raise StatisticsError("no mode for empty data")
    return c[0][0]


def multimode(data):
    c = Counter(iter(data))
    m = max(c.values(), default=0)
    return [v for v, n in c.items() if n == m]


def _ss(data, c=None):
    data, T, tot = _exact(data)
    if c is None:
        c = tot / len(data) if data else 0
    c = Fraction(c)
    return data, T, sum(((Fraction(x) - c) ** 2 for x in data), Fraction(0))


def variance(data, xbar=None):
    data, T, ss = _ss(data, xbar)
    if len(data) < 2:
        raise StatisticsError("variance requires at least two data points")
    return _back(ss / (len(data) - 1), T)


def pvariance(data, mu=None):
    data, T, ss = _ss(data, mu)
    if not data:
        raise StatisticsError("pvariance requires at least one data point")
    return _back(ss / len(data), T)


def _sqrt(v, T):
    """Correctly rounded square root of a fraction."""
    if T is Decimal:
        return (Decimal(v.numerator) / Decimal(v.denominator)).sqrt()
    n, d = v.numerator, v.denominator
    if n == 0:
        return 0.0
    q = (n.bit_length() - d.bit_length() - 109) // 2
    if q >= 0:
        num, den = n, d << 2 * q
    else:
        num, den = n << -2 * q, d
    a = math.isqrt(num // den)
    a |= a * a * den != num
    return math.ldexp(a, q)


def stdev(data, xbar=None):
    data, T, ss = _ss(data, xbar)
    if len(data) < 2:
        raise StatisticsError("stdev requires at least two data points")
    return _sqrt(ss / (len(data) - 1), T)


def pstdev(data, mu=None):
    data, T, ss = _ss(data, mu)
    if not data:
        raise StatisticsError("pstdev requires at least one data point")
    return _sqrt(ss / len(data), T)


def quantiles(data, *, n=4, method="exclusive"):
    if n < 1:
        raise StatisticsError("n must be at least 1")
    data = sorted(data)
    ld = len(data)
    if ld < 2:
        raise StatisticsError("must have at least two data points")
    out = []
    if method == "inclusive":
        m = ld - 1
        for i in range(1, n):
            j, d = divmod(i * m, n)
            out.append((data[j] * (n - d) + data[j + 1] * d) / n)
        return out
    m = ld + 1
    for i in range(1, n):
        j = i * m // n
        j = 1 if j < 1 else ld - 1 if j > ld - 1 else j
        d = i * m - j * n
        out.append((data[j - 1] * (n - d) + data[j] * d) / n)
    return out


def covariance(x, y):
    n = len(x)
    if n < 2:
        raise StatisticsError("covariance requires at least two data points")
    mx, my = fmean(x), fmean(y)
    return math.fsum((a - mx) * (b - my) for a, b in zip(x, y)) / (n - 1)


def correlation(x, y):
    mx, my = fmean(x), fmean(y)
    sxy = math.fsum((a - mx) * (b - my) for a, b in zip(x, y))
    try:
        return sxy / math.sqrt(math.fsum((a - mx) ** 2 for a in x) * math.fsum((b - my) ** 2 for b in y))
    except ZeroDivisionError:
        raise StatisticsError("at least one of the inputs is constant") from None


def linear_regression(x, y, *, proportional=False):
    from collections import namedtuple
    mx, my = fmean(x), fmean(y)
    s = covariance(x, y) / variance(list(map(float, x)))
    return namedtuple("LinearRegression", ("slope", "intercept"))(s, my - s * mx)


class NormalDist:
    def __init__(self, mu=0.0, sigma=1.0):
        if sigma < 0:
            raise StatisticsError("sigma must be non-negative")
        self._mu, self._sigma = float(mu), float(sigma)
    mean = median = mode = property(lambda s: s._mu)
    stdev = property(lambda s: s._sigma)
    variance = property(lambda s: s._sigma ** 2)

    @classmethod
    def from_samples(cls, data):
        data = list(data)
        return cls(fmean(data), stdev(data))

    def pdf(self, x):
        v = self._sigma ** 2
        d = x - self._mu
        return math.exp(d * d / (-2.0 * v)) / math.sqrt(math.tau * v)

    def cdf(self, x):
        return 0.5 * math.erfc((self._mu - x) / (self._sigma * math.sqrt(2.0)))

    def __repr__(self):
        return f"NormalDist(mu={self._mu!r}, sigma={self._sigma!r})"
