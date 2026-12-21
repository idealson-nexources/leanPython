"""Decimal arithmetic (General Decimal Arithmetic, default-context rounding and exponents)."""
import numbers as _numbers

ROUND_DOWN, ROUND_HALF_UP, ROUND_HALF_EVEN, ROUND_CEILING = "ROUND_DOWN", "ROUND_HALF_UP", "ROUND_HALF_EVEN", "ROUND_CEILING"
ROUND_FLOOR, ROUND_UP, ROUND_HALF_DOWN, ROUND_05UP = "ROUND_FLOOR", "ROUND_UP", "ROUND_HALF_DOWN", "ROUND_05UP"
MAX_PREC = 999999999999999999


class DecimalException(ArithmeticError):
    pass


class InvalidOperation(DecimalException):
    pass


class ConversionSyntax(InvalidOperation):
    pass


class DivisionByZero(DecimalException, ZeroDivisionError):
    pass


class DivisionUndefined(InvalidOperation, ZeroDivisionError):
    pass


class Inexact(DecimalException):
    pass


class Rounded(DecimalException):
    pass


class Overflow(Inexact, Rounded):
    pass


class Underflow(Inexact, Rounded):
    pass


class FloatOperation(DecimalException, TypeError):
    pass


class Context:
    def __init__(self, prec=28, rounding=ROUND_HALF_EVEN, Emin=-999999, Emax=999999, capitals=1, clamp=0, flags=None, traps=None):
        self.prec, self.rounding, self.Emin, self.Emax, self.capitals, self.clamp = prec, rounding, Emin, Emax, capitals, clamp
        self.flags = {}
        self.traps = {InvalidOperation: True, DivisionByZero: True, Overflow: True}

    def copy(self):
        return Context(self.prec, self.rounding, self.Emin, self.Emax, self.capitals, self.clamp)

    def create_decimal(self, v=0):
        return Decimal(v)._fix(self)

    def quantize(self, a, b):
        return Decimal(a).quantize(b, context=self)

    def divide(self, a, b):
        with localcontext(self):
            return Decimal(a) / Decimal(b)

    def sqrt(self, a):
        return Decimal(a).sqrt(self)

    def __repr__(self):
        return f"Context(prec={self.prec}, rounding={self.rounding}, Emin={self.Emin}, Emax={self.Emax}, capitals={self.capitals}, clamp={self.clamp}, flags=[], traps=[InvalidOperation, DivisionByZero, Overflow])"


DefaultContext = Context()
BasicContext = Context(prec=9, rounding=ROUND_HALF_UP)
ExtendedContext = Context(prec=9)
_ctx = Context()


def getcontext():
    return _ctx


def setcontext(c):
    global _ctx
    _ctx = c


class localcontext:
    def __init__(self, ctx=None, **kw):
        self.new = (ctx or _ctx).copy()
        for k, v in kw.items():
            setattr(self.new, k, v)

    def __enter__(self):
        self.old = getcontext()
        setcontext(self.new)
        return self.new

    def __exit__(self, *exc):
        setcontext(self.old)


def _round_div(c, d, mode, neg):
    """Round the quotient c/d (both non-negative) to an integer."""
    q, r = divmod(c, d)
    if r == 0:
        return q
    t = r * 2
    if mode == ROUND_HALF_EVEN:
        up = t > d or (t == d and q & 1)
    elif mode == ROUND_HALF_UP:
        up = t >= d
    elif mode == ROUND_HALF_DOWN:
        up = t > d
    elif mode == ROUND_DOWN:
        up = False
    elif mode == ROUND_UP:
        up = True
    elif mode == ROUND_CEILING:
        up = not neg
    elif mode == ROUND_FLOOR:
        up = neg
    elif mode == ROUND_05UP:
        up = q % 5 == 0
    else:
        raise TypeError("valid values for rounding are: [ROUND_CEILING, ROUND_FLOOR, ROUND_UP, ROUND_DOWN, ROUND_HALF_UP, ROUND_HALF_DOWN, ROUND_HALF_EVEN, ROUND_05UP]")
    return q + 1 if up else q


class Decimal(_numbers.Number):
    """`_s` sign, `_c` coefficient, `_e` exponent; `_k` is None, "F" (infinity), "n" (NaN) or "N"."""
    __slots__ = ("_s", "_c", "_e", "_k")

    def __new__(cls, value="0", context=None):
        if type(value) is Decimal or isinstance(value, Decimal):
            return cls._mk(value._s, value._c, value._e, value._k)
        if isinstance(value, int):
            return cls._mk(1 if value < 0 else 0, abs(int(value)), 0)
        if isinstance(value, float):
            if value != value:
                return cls._mk(0, 0, 0, "n")
            if value in (float("inf"), float("-inf")):
                return cls._mk(1 if value < 0 else 0, 0, 0, "F")
            n, d = abs(value).as_integer_ratio()
            k = d.bit_length() - 1
            import math
            return cls._mk(1 if math.copysign(1.0, value) < 0 else 0, n * 5 ** k, -k)
        if isinstance(value, str):
            return cls._parse(value)
        if isinstance(value, (tuple, list)):
            s, ds, e = value
            c = int("".join(map(str, ds)) or "0")
            return cls._mk(s, c, e) if isinstance(e, int) else cls._mk(s, c, 0, e)
        raise TypeError(f"conversion from {type(value).__name__} to Decimal is not supported")

    @classmethod
    def _parse(cls, text):
        s = text.strip().replace("_", "")
        neg = 0
        t = s
        if t[:1] in ("+", "-"):
            neg = int(t[0] == "-")
            t = t[1:]
        l = t.lower()
        if l in ("inf", "infinity"):
            return cls._mk(neg, 0, 0, "F")
        if l.startswith("nan") or l.startswith("snan"):
            return cls._mk(neg, int(l[l.index("nan") + 3:] or 0), 0, "N" if l[0] == "s" else "n")
        m, _, e = l.partition("e")
        i, dot, f = m.partition(".")
        ds = i + f
        es = e[1:] if e[:1] in ("+", "-") else e
        if not ds.isdigit() or ("e" in l and not es.isdigit()):
            raise InvalidOperation([ConversionSyntax])
        return cls._mk(neg, int(ds), (int(e) if e else 0) - len(f))

    @classmethod
    def _mk(cls, s, c, e, k=None):
        self = object.__new__(cls)
        self._s, self._c, self._e, self._k = s, c, e, k
        return self

    @classmethod
    def from_float(cls, f):
        return cls(f)

    def _digits(self):
        return len(str(self._c)) if self._c else 1

    def _fix(self, ctx=None):
        ctx = ctx or _ctx
        if self._k:
            return self
        if self._c:
            n = self._digits() - ctx.prec
            e = self._e
            if n > 0:
                c = _round_div(self._c, 10 ** n, ctx.rounding, self._s)
                if len(str(c)) > ctx.prec:
                    c //= 10
                    n += 1
                return Decimal._mk(self._s, c, e + n)._lim(ctx)
        return self._lim(ctx)

    def _lim(self, ctx):
        if self._c and self._e + self._digits() - 1 > ctx.Emax:
            raise Overflow([Overflow, Inexact, Rounded])
        tiny = ctx.Emin - ctx.prec + 1
        if self._e < tiny:
            return Decimal._mk(self._s, _round_div(self._c, 10 ** (tiny - self._e), ctx.rounding, self._s), tiny)
        return self

    # -- conversion ------------------------------------------------------
    def __str__(self, eng=False):
        sg = "-" if self._s else ""
        if self._k:
            return sg + {"F": "Infinity", "n": "NaN", "N": "sNaN"}[self._k] + (str(self._c) if self._k != "F" and self._c else "")
        d = str(self._c)
        left = self._e + len(d)
        if self._e <= 0 and left > -6:
            dot = left
        elif not eng:
            dot = 1
        elif self._c == 0:
            dot = (left + 1) % 3 - 1
        else:
            dot = (left - 1) % 3 + 1
        if dot <= 0:
            i, f = "0", "." + "0" * -dot + d
        elif dot >= len(d):
            i, f = d + "0" * (dot - len(d)), ""
        else:
            i, f = d[:dot], "." + d[dot:]
        return sg + i + f + ("" if left == dot else f"E{left - dot:+d}")

    def to_eng_string(self, context=None):
        return self.__str__(True)

    def __repr__(self):
        return f"Decimal('{self}')"

    def __format__(self, spec, context=None):
        import re
        m = re.fullmatch(r"(?:(.)?([<>=^]))?([-+ ])?(z)?(#)?(0)?(\d+)?([,_])?(?:\.(\d+))?([eEfFgGn%])?", spec, re.DOTALL)
        if m is None:
            raise ValueError("invalid format string")
        fill, align, sign, _z, _alt, zero, width, sep, prec, ty = m.groups()
        x = self
        if self._k:
            body = str(abs(self)) if self._k == "F" else "NaN"
        else:
            if ty == "%":
                x = Decimal._mk(x._s, x._c, x._e + 2)
            p = int(prec) if prec is not None else None
            rnd = _ctx.rounding
            if p is not None:
                if ty in ("e", "E"):
                    n = x._digits() - (p + 1)
                    if n > 0:
                        c = _round_div(x._c, 10 ** n, rnd, x._s)
                        if len(str(c)) > p + 1:
                            c //= 10
                            n += 1
                        x = Decimal._mk(x._s, c, x._e + n)
                elif ty in ("f", "F", "%"):
                    x = x._rescale(-p, rnd)
                else:
                    p = p or 1
                    n = x._digits() - p
                    if n > 0:
                        c = _round_div(x._c, 10 ** n, rnd, x._s)
                        if len(str(c)) > p:
                            c //= 10
                            n += 1
                        x = Decimal._mk(x._s, c, x._e + n)
            if x._c == 0 and x._e > 0 and ty in ("f", "F", "%"):
                x = Decimal._mk(x._s, 0, 0)
            d = str(x._c)
            left = x._e + len(d)
            if ty in ("e", "E"):
                dot = 1 if x._c or p is None else 1 - p
                dot = 1
                if x._c == 0 and p is not None:
                    d = "0" * (p + 1)
                    left = 1
                elif p is not None and len(d) < p + 1:
                    d += "0" * (p + 1 - len(d))
            elif ty in ("f", "F", "%"):
                dot = left
            else:
                dot = left if x._e <= 0 and left > -6 else 1
            if dot <= 0:
                i, f = "0", "0" * -dot + d
            elif dot >= len(d):
                i, f = d + "0" * (dot - len(d)), ""
            else:
                i, f = d[:dot], d[dot:]
            if sep:
                i = format(int(i), sep)
            body = i + ("." + f if f else "")
            if left != dot or ty in ("e", "E"):
                body += f"{'e' if ty in ('e', 'g') else 'E'}{left - dot:+d}"
            if ty == "%":
                body += "%"
        sg = "-" if x._s else "" if sign in (None, "-") else sign
        w = int(width or 0)
        if zero and not align:
            fill, align = "0", "="
        fill = fill or " "
        align = align or ">"
        pad = max(0, w - len(sg) - len(body))
        if align == "=":
            return sg + fill * pad + body
        s = sg + body
        return s + fill * pad if align == "<" else fill * pad + s if align == ">" else fill * (pad // 2) + s + fill * (pad - pad // 2)

    def __int__(self):
        if self._k:
            raise (OverflowError("cannot convert Infinity to integer") if self._k == "F" else ValueError("cannot convert NaN to integer"))
        v = self._c * 10 ** self._e if self._e >= 0 else self._c // 10 ** -self._e
        return -v if self._s else v
    __trunc__ = __int__

    def __float__(self):
        return float(str(self))

    def __complex__(self):
        return complex(float(self))

    def __bool__(self):
        return bool(self._k) or self._c != 0

    def as_tuple(self):
        return DecimalTuple(self._s, (0,) if self._k == "F" else tuple(map(int, str(self._c))), self._k or self._e)

    def as_integer_ratio(self):
        if self._k:
            raise (OverflowError("cannot convert Infinity to integer ratio") if self._k == "F" else ValueError("cannot convert NaN to integer ratio"))
        import math
        n, d = (self._c * 10 ** self._e, 1) if self._e >= 0 else (self._c, 10 ** -self._e)
        g = math.gcd(n, d)
        return (-n if self._s else n) // g, d // g

    def __hash__(self):
        if self._k:
            return 314159 * (-1 if self._s else 1) if self._k == "F" else 0
        n, d = self.as_integer_ratio()
        from fractions import Fraction
        return hash(Fraction(n, d))

    # -- predicates ------------------------------------------------------
    def is_nan(self):
        return self._k in ("n", "N")

    def is_snan(self):
        return self._k == "N"

    def is_infinite(self):
        return self._k == "F"

    def is_finite(self):
        return self._k is None

    def is_zero(self):
        return not self._k and self._c == 0

    def is_signed(self):
        return bool(self._s)

    def adjusted(self):
        return 0 if self._k else self._e + self._digits() - 1

    def same_quantum(self, o):
        return self._e == o._e

    # -- comparison ------------------------------------------------------
    @staticmethod
    def _conv(o, exact=False):
        if isinstance(o, Decimal):
            return o
        if isinstance(o, int):
            return Decimal(o)
        if exact and isinstance(o, float):
            return Decimal(o)
        if exact and isinstance(o, _numbers.Rational):
            return NotImplemented
        return NotImplemented

    def _cmp(self, o):
        if self._k or o._k:
            a = 0 if not self._k else -1 if self._s else 1
            b = 0 if not o._k else -1 if o._s else 1
            return (a > b) - (a < b)
        e = min(self._e, o._e)
        a = self._c * 10 ** (self._e - e) * (-1 if self._s else 1)
        b = o._c * 10 ** (o._e - e) * (-1 if o._s else 1)
        return (a > b) - (a < b)

    def __eq__(self, o):
        o = self._conv(o, True)
        if o is NotImplemented:
            return o
        return not self.is_nan() and not o.is_nan() and self._cmp(o) == 0

    def _order(self, o, f):
        o = self._conv(o, True)
        if o is NotImplemented:
            return o
        if self.is_nan() or o.is_nan():
            raise InvalidOperation([InvalidOperation])
        return f(self._cmp(o))

    def __lt__(self, o):
        return self._order(o, lambda c: c < 0)

    def __le__(self, o):
        return self._order(o, lambda c: c <= 0)

    def __gt__(self, o):
        return self._order(o, lambda c: c > 0)

    def __ge__(self, o):
        return self._order(o, lambda c: c >= 0)

    def compare(self, o, context=None):
        return Decimal(self._cmp(Decimal(o)))

    def max(self, o, context=None):
        o = Decimal(o)
        return self if self._cmp(o) >= 0 else o

    def min(self, o, context=None):
        o = Decimal(o)
        return self if self._cmp(o) <= 0 else o

    # -- arithmetic ------------------------------------------------------
    def __neg__(self):
        if self._c == 0 and not self._k:
            return Decimal._mk(0, 0, self._e)
        return Decimal._mk(1 - self._s, self._c, self._e, self._k)._fix()

    def __pos__(self):
        if self._c == 0 and not self._k:
            return Decimal._mk(0, 0, self._e)
        return self._fix()

    def __abs__(self):
        return Decimal._mk(0, self._c, self._e, self._k)._fix()

    def copy_abs(self):
        return Decimal._mk(0, self._c, self._e, self._k)

    def copy_negate(self):
        return Decimal._mk(1 - self._s, self._c, self._e, self._k)

    def copy_sign(self, o):
        return Decimal._mk(o._s, self._c, self._e, self._k)

    def _nan(self, o):
        for x in (self, o):
            if x.is_nan():
                return Decimal._mk(x._s, x._c, 0, "n")

    def __add__(self, o):
        o = self._conv(o)
        if o is NotImplemented:
            return o
        if self._k or o._k:
            n = self._nan(o)
            if n is not None:
                return n
            if self._k and o._k and self._s != o._s:
                raise InvalidOperation([InvalidOperation])
            return self if self._k else o
        e = min(self._e, o._e)
        a = self._c * 10 ** (self._e - e)
        b = o._c * 10 ** (o._e - e)
        v = (-a if self._s else a) + (-b if o._s else b)
        s = 1 if v < 0 else 0
        if v == 0:
            s = 1 if (self._s and o._s) or (_ctx.rounding == ROUND_FLOOR and self._s != o._s) else 0
        return Decimal._mk(s, abs(v), e)._fix()
    __radd__ = __add__

    def __sub__(self, o):
        o = self._conv(o)
        if o is NotImplemented:
            return o
        return self + Decimal._mk(1 - o._s, o._c, o._e, o._k)

    def __rsub__(self, o):
        o = self._conv(o)
        return o if o is NotImplemented else o - self

    def __mul__(self, o):
        o = self._conv(o)
        if o is NotImplemented:
            return o
        s = self._s ^ o._s
        if self._k or o._k:
            n = self._nan(o)
            if n is not None:
                return n
            if self.is_zero() or o.is_zero():
                raise InvalidOperation([InvalidOperation])
            return Decimal._mk(s, 0, 0, "F")
        return Decimal._mk(s, self._c * o._c, self._e + o._e)._fix()
    __rmul__ = __mul__

    def __truediv__(self, o):
        o = self._conv(o)
        if o is NotImplemented:
            return o
        s = self._s ^ o._s
        if self._k or o._k:
            n = self._nan(o)
            if n is not None:
                return n
            if self._k and o._k:
                raise InvalidOperation([InvalidOperation])
            return Decimal._mk(s, 0, 0, "F") if self._k else Decimal._mk(s, 0, _ctx.Emin - _ctx.prec + 1)
        if o._c == 0:
            raise (InvalidOperation([DivisionUndefined]) if self._c == 0 else DivisionByZero([DivisionByZero]))
        ideal = self._e - o._e
        if self._c == 0:
            return Decimal._mk(s, 0, ideal)._fix()
        shift = max(0, o._digits() - self._digits() + _ctx.prec + 1)
        e = ideal - shift
        c, r = divmod(self._c * 10 ** shift, o._c)
        if r:
            if c % 5 == 0:
                c += 1
        else:
            while e < ideal and c % 10 == 0:
                c //= 10
                e += 1
        return Decimal._mk(s, c, e)._fix()

    def __rtruediv__(self, o):
        o = self._conv(o)
        return o if o is NotImplemented else o / self

    def _divmod(self, o):
        if self._k or o._c == 0 and not o._k:
            if o._c == 0 and not o._k and not self._k:
                raise (InvalidOperation([DivisionUndefined]) if self._c == 0 else DivisionByZero([DivisionByZero]))
            raise InvalidOperation([InvalidOperation])
        if o._k:
            return Decimal._mk(self._s ^ o._s, 0, 0), self
        e = min(self._e, o._e)
        q, r = divmod(self._c * 10 ** (self._e - e), o._c * 10 ** (o._e - e))
        if len(str(q)) > _ctx.prec:
            raise InvalidOperation([InvalidOperation])
        return Decimal._mk(self._s ^ o._s, q, 0), Decimal._mk(self._s, r, e)._fix()

    def __floordiv__(self, o):
        o = self._conv(o)
        return o if o is NotImplemented else self._divmod(o)[0]

    def __mod__(self, o):
        o = self._conv(o)
        if o is NotImplemented:
            return o
        if o._c == 0 and not o._k:
            raise InvalidOperation([DivisionUndefined if self._c == 0 else InvalidOperation])
        return self._divmod(o)[1]

    def __divmod__(self, o):
        o = self._conv(o)
        return o if o is NotImplemented else self._divmod(o)

    def __rfloordiv__(self, o):
        o = self._conv(o)
        return o if o is NotImplemented else o // self

    def __rmod__(self, o):
        o = self._conv(o)
        return o if o is NotImplemented else o % self

    def __pow__(self, o, mod=None):
        o = self._conv(o)
        if o is NotImplemented:
            return o
        if mod is not None:
            return Decimal(pow(int(self), int(o), int(mod)))
        if not o._k and o == o.to_integral_value():
            n = int(o)
            if self._c == 0 and not self._k:
                if n == 0:
                    raise InvalidOperation([InvalidOperation])
                if n < 0:
                    return Decimal._mk(self._s & n & 1, 0, 0, "F")
            with localcontext() as c:
                c.prec += 10
                r = Decimal(1)
                b = self
                k = abs(n)
                while k:
                    if k & 1:
                        r = r * b
                    k >>= 1
                    if k:
                        b = b * b
                if n < 0:
                    r = Decimal(1) / r
            r = r._fix()
            return r
        if self._s and self._c:
            raise InvalidOperation([InvalidOperation])
        with localcontext() as c:
            c.prec += 10
            r = (o * self.ln()).exp()
        return r._fix()

    def __rpow__(self, o):
        o = self._conv(o)
        return o if o is NotImplemented else o ** self

    def sqrt(self, context=None):
        ctx = context or _ctx
        if self._k:
            if self._k == "F" and self._s:
                raise InvalidOperation([InvalidOperation])
            return self
        if self._c == 0:
            return Decimal._mk(self._s, 0, self._e // 2)
        if self._s:
            raise InvalidOperation([InvalidOperation])
        import math
        prec = ctx.prec + 1
        e = self._e >> 1
        if self._e & 1:
            c = self._c * 10
            l = (self._digits() >> 1) + 1
        else:
            c = self._c
            l = self._digits() + 1 >> 1
        shift = prec - l
        if shift >= 0:
            c *= 100 ** shift
            exact = True
        else:
            c, rem = divmod(c, 100 ** -shift)
            exact = not rem
        e -= shift
        n = math.isqrt(c)
        exact = exact and n * n == c
        if exact:
            n = n // 10 ** shift if shift >= 0 else n * 10 ** -shift
            e += shift
        elif n % 5 == 0:
            n += 1
        r = Decimal._mk(0, n, e)
        c2 = ctx.copy()
        c2.rounding = ROUND_HALF_EVEN
        return r._fix(c2)

    def _series(self, f):
        """Evaluate `f` with extra precision and round the result."""
        with localcontext() as c:
            c.prec += 12
            c.rounding = ROUND_HALF_EVEN
            r = f()
        return r._fix()

    def exp(self, context=None):
        if self._k == "F":
            return Decimal(0) if self._s else self
        if self._c == 0:
            return Decimal(1)

        def go():
            k = max(0, self.adjusted() + 1) * 4 + 4
            x = self / Decimal(2 ** k)
            s = t = Decimal(1)
            n = 0
            while True:
                n += 1
                t = t * x / n
                s2 = s + t
                if s2 == s:
                    break
                s = s2
            for _ in range(k):
                s = s * s
            return s
        return self._series(go)

    def ln(self, context=None):
        if self._k == "F" and not self._s:
            return self
        if self._c == 0:
            return Decimal._mk(1, 0, 0, "F")
        if self._s:
            raise InvalidOperation([InvalidOperation])
        if self == 1:
            return Decimal(0)

        def atanh2(y):
            t = s = y
            y2 = y * y
            n = 1
            while True:
                t = t * y2
                n += 2
                s2 = s + t / n
                if s2 == s:
                    return s * 2
                s = s2

        def go():
            a = self.adjusted()
            m = Decimal._mk(0, self._c, self._e - a)
            two = atanh2(Decimal(1) / 3)
            k = 0
            while m > Decimal("1.5"):
                m = m / 2
                k += 1
            ten = two * 3 + atanh2(Decimal(1) / 9)
            return atanh2((m - 1) / (m + 1)) + two * k + ten * a
        return self._series(go)

    def log10(self, context=None):
        if not self._k and not self._s and str(self._c).strip("0") == "1":
            return Decimal(self.adjusted())
        return self._series(lambda: self.ln() / Decimal(10).ln())

    def _rescale(self, e, rounding):
        if self._k:
            return self
        if self._e >= e:
            return Decimal._mk(self._s, self._c * 10 ** (self._e - e), e)
        return Decimal._mk(self._s, _round_div(self._c, 10 ** (e - self._e), rounding, self._s), e)

    def quantize(self, exp, rounding=None, context=None):
        exp = Decimal(exp)
        ctx = context or _ctx
        if self._k or exp._k:
            if self._k == exp._k == "F":
                return self
            raise InvalidOperation([InvalidOperation])
        r = self._rescale(exp._e, rounding or ctx.rounding)
        if r._digits() > ctx.prec:
            raise InvalidOperation([InvalidOperation])
        return r

    def to_integral_value(self, rounding=None, context=None):
        return self if self._k or self._e >= 0 else self._rescale(0, rounding or _ctx.rounding)
    to_integral = to_integral_exact = to_integral_value

    def normalize(self, context=None):
        x = self._fix()
        if x._k:
            return x
        if x._c == 0:
            return Decimal._mk(x._s, 0, 0)
        c, e = x._c, x._e
        while c % 10 == 0:
            c //= 10
            e += 1
        return Decimal._mk(x._s, c, e)

    def __round__(self, n=None):
        if n is None:
            return int(self._rescale(0, ROUND_HALF_EVEN)) if not self._k else int(self)
        return self._rescale(-n, ROUND_HALF_EVEN)

    def __floor__(self):
        return int(self._rescale(0, ROUND_FLOOR)) if not self._k else int(self)

    def __ceil__(self):
        return int(self._rescale(0, ROUND_CEILING)) if not self._k else int(self)

    def scaleb(self, o, context=None):
        return Decimal._mk(self._s, self._c, self._e + int(o), self._k)._fix()

    def fma(self, a, b, context=None):
        a = Decimal(a)
        return Decimal._mk(self._s ^ a._s, self._c * a._c, self._e + a._e) + Decimal(b)

    def number_class(self):
        return "NaN" if self.is_nan() else ("-" if self._s else "+") + ("Infinity" if self._k else "Zero" if not self._c else "Normal")

    def __copy__(self):
        return self

    def __deepcopy__(self, memo):
        return self
    real = property(lambda self: self)
    imag = property(lambda self: Decimal(0))


from collections import namedtuple as _nt
DecimalTuple = _nt("DecimalTuple", "sign digits exponent")
