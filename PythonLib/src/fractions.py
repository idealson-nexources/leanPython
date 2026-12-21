"""Rational numbers."""
import math
import numbers
import operator


class Fraction(numbers.Rational):
    __slots__ = ("_n", "_d")

    def __new__(cls, numerator=0, denominator=None):
        self = object.__new__(cls)
        if denominator is None:
            if type(numerator) is int:
                self._n, self._d = numerator, 1
                return self
            if isinstance(numerator, Fraction) or isinstance(numerator, int):
                self._n, self._d = numerator.numerator, numerator.denominator
                return self
            if isinstance(numerator, str):
                import re
                m = re.fullmatch(r"\s*([-+]?)(?=\d|\.\d)(\d*|\d+(?:_\d+)*)(?:/(\d+))?(?:\.(\d*))?(?:[eE]([-+]?\d+))?\s*", numerator)
                if m is None or (m.group(3) and (m.group(4) is not None or m.group(5))):
                    raise ValueError(f"Invalid literal for Fraction: {numerator!r}")
                n = int(m.group(2) or "0")
                d = int(m.group(3) or "1")
                if m.group(4):
                    n = n * 10 ** len(m.group(4)) + int(m.group(4))
                    d *= 10 ** len(m.group(4))
                if m.group(5):
                    e = int(m.group(5))
                    if e >= 0:
                        n *= 10 ** e
                    else:
                        d *= 10 ** -e
                numerator, denominator = (-n if m.group(1) == "-" else n), d
            elif isinstance(numerator, float) or hasattr(numerator, "as_integer_ratio"):
                self._n, self._d = numerator.as_integer_ratio()
                return self
            else:
                raise TypeError("argument should be a string or a Rational instance")
        elif type(numerator) is not int or type(denominator) is not int:
            if not isinstance(numerator, numbers.Rational) or not isinstance(denominator, numbers.Rational):
                raise TypeError("both arguments should be Rational instances")
            numerator, denominator = numerator.numerator * denominator.denominator, denominator.numerator * numerator.denominator
        if denominator == 0:
            raise ZeroDivisionError(f"Fraction({numerator}, 0)")
        g = math.gcd(numerator, denominator)
        if denominator < 0:
            g = -g
        self._n, self._d = numerator // g, denominator // g
        return self

    @classmethod
    def from_float(cls, f):
        return cls(*f.as_integer_ratio()) if not isinstance(f, int) else cls(f)
    from_decimal = from_float

    numerator = property(lambda s: s._n)
    denominator = property(lambda s: s._d)

    def as_integer_ratio(self):
        return self._n, self._d

    def is_integer(self):
        return self._d == 1

    def limit_denominator(self, max_denominator=1000000):
        if max_denominator < 1:
            raise ValueError("max_denominator should be at least 1")
        if self._d <= max_denominator:
            return Fraction(self)
        p0, q0, p1, q1 = 0, 1, 1, 0
        n, d = self._n, self._d
        while True:
            a = n // d
            q2 = q0 + a * q1
            if q2 > max_denominator:
                break
            p0, q0, p1, q1 = p1, q1, p0 + a * p1, q2
            n, d = d, n - a * d
        k = (max_denominator - q0) // q1
        if 2 * d * (q0 + k * q1) <= self._d:
            return Fraction(p1, q1)
        return Fraction(p0 + k * p1, q0 + k * q1)

    def __repr__(self):
        return f"{type(self).__name__}({self._n}, {self._d})"

    def __str__(self):
        return str(self._n) if self._d == 1 else f"{self._n}/{self._d}"

    def __format__(self, spec):
        if not spec:
            return str(self)
        import re
        m = re.fullmatch(r"(.*?)(?:\.(\d+))?([fF%])", spec)
        if m:
            p = int(m.group(2) or 6)
            v = self * 100 if m.group(3) == "%" else self
            n = round(abs(v) * 10 ** p)
            s = str(n).rjust(p + 1, "0")
            s = s[:-p] + "." + s[-p:] if p else s
            return format(("-" if v < 0 else "") + s + ("%" if m.group(3) == "%" else ""), m.group(1).replace(",", ""))
        return format(float(self), spec)

    def _bin(self, o, f, ff):
        if isinstance(o, numbers.Rational):
            return f(self._n, self._d, o.numerator, o.denominator)
        if isinstance(o, float):
            return ff(float(self), o)
        if isinstance(o, complex):
            return ff(complex(self), o)
        return NotImplemented

    def _rbin(self, o, f, ff):
        if isinstance(o, numbers.Rational):
            return f(o.numerator, o.denominator, self._n, self._d)
        if isinstance(o, float):
            return ff(o, float(self))
        if isinstance(o, complex):
            return ff(o, complex(self))
        return NotImplemented

    def __pow__(self, o):
        if isinstance(o, numbers.Rational):
            if o.denominator == 1:
                e = o.numerator
                if e >= 0:
                    return Fraction(self._n ** e, self._d ** e)
                if self._n == 0:
                    raise ZeroDivisionError(f"Fraction({self._d ** -e}, 0)")
                return Fraction(self._d ** -e, self._n ** -e)
            return float(self) ** float(o)
        return float(self) ** o if isinstance(o, (float, complex)) else NotImplemented

    def __rpow__(self, o):
        if self._d == 1 and self._n >= 0:
            return o ** self._n
        return o ** float(self)

    def __neg__(self):
        return Fraction(-self._n, self._d)

    def __pos__(self):
        return Fraction(self._n, self._d)

    def __abs__(self):
        return Fraction(abs(self._n), self._d)

    def __trunc__(self):
        return -(-self._n // self._d) if self._n < 0 else self._n // self._d
    __int__ = __trunc__

    def __floor__(self):
        return self._n // self._d

    def __ceil__(self):
        return -(-self._n // self._d)

    def __float__(self):
        return self._n / self._d

    def __complex__(self):
        return complex(float(self))

    def __round__(self, ndigits=None):
        if ndigits is None:
            f, r = divmod(self._n, self._d)
            if r * 2 < self._d or (r * 2 == self._d and f % 2 == 0):
                return f
            return f + 1
        s = 10 ** abs(ndigits)
        return Fraction(round(self * s), s) if ndigits > 0 else Fraction(round(self / s) * s)

    def __hash__(self):
        if self._d == 1:
            return hash(self._n)
        try:
            inv = pow(self._d, -1, 2305843009213693951)
        except ValueError:
            h = 314159
        else:
            h = hash(hash(abs(self._n)) * inv)
        r = h if self._n >= 0 else -h
        return -2 if r == -1 else r

    def __bool__(self):
        return self._n != 0

    def __eq__(self, o):
        if isinstance(o, numbers.Rational):
            return self._n == o.numerator and self._d == o.denominator
        if isinstance(o, float):
            if math.isnan(o) or math.isinf(o):
                return False
            return self == Fraction(o)
        return NotImplemented

    def _cmp(self, o, f):
        if isinstance(o, numbers.Rational):
            return f(self._n * o.denominator, self._d * o.numerator)
        if isinstance(o, float):
            return f(0.0, o) if math.isnan(o) or math.isinf(o) else f(self, Fraction(o))
        return NotImplemented

    def __lt__(self, o):
        return self._cmp(o, operator.lt)

    def __le__(self, o):
        return self._cmp(o, operator.le)

    def __gt__(self, o):
        return self._cmp(o, operator.gt)

    def __ge__(self, o):
        return self._cmp(o, operator.ge)

    def __copy__(self):
        return self

    def __deepcopy__(self, memo):
        return self


def _ops():
    table = {
        "add": (lambda a, b, c, d: Fraction(a * d + c * b, b * d), operator.add),
        "sub": (lambda a, b, c, d: Fraction(a * d - c * b, b * d), operator.sub),
        "mul": (lambda a, b, c, d: Fraction(a * c, b * d), operator.mul),
        "truediv": (lambda a, b, c, d: Fraction(a * d, b * c), operator.truediv),
        "floordiv": (lambda a, b, c, d: (a * d) // (b * c), operator.floordiv),
        "mod": (lambda a, b, c, d: Fraction((a * d) % (c * b), b * d), operator.mod),
        "divmod": (lambda a, b, c, d: ((a * d) // (b * c), Fraction((a * d) % (c * b), b * d)), divmod)}
    for n, (f, ff) in table.items():
        setattr(Fraction, f"__{n}__", lambda s, o, f=f, ff=ff: s._bin(o, f, ff))
        setattr(Fraction, f"__r{n}__", lambda s, o, f=f, ff=ff: s._rbin(o, f, ff))


_ops()
