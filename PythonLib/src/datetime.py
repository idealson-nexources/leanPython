"""Dates and times (proleptic Gregorian calendar; local time is UTC)."""
import time as _time

MINYEAR, MAXYEAR = 1, 9999
_MON = ["January", "February", "March", "April", "May", "June", "July", "August", "September", "October", "November", "December"]
_DAY = ["Monday", "Tuesday", "Wednesday", "Thursday", "Friday", "Saturday", "Sunday"]
_CUM = [0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334]


def _leap(y):
    return y % 4 == 0 and (y % 100 != 0 or y % 400 == 0)


def _dim(y, m):
    return 29 if m == 2 and _leap(y) else [31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31][m - 1]


def _ord(y, m, d):
    p = y - 1
    return p * 365 + p // 4 - p // 100 + p // 400 + _CUM[m - 1] + (m > 2 and _leap(y)) + d


def _from_ord(n):
    n -= 1
    q400, n = divmod(n, 146097)
    q100, n = divmod(n, 36524)
    q4, n = divmod(n, 1461)
    q1, n = divmod(n, 365)
    y = q400 * 400 + q100 * 100 + q4 * 4 + q1 + 1
    if q100 == 4 or q1 == 4:
        return y - 1, 12, 31
    m = 1
    while n >= _dim(y, m):
        n -= _dim(y, m)
        m += 1
    return y, m, n + 1


class timedelta:
    __slots__ = ("days", "seconds", "microseconds")

    def __new__(cls, days=0, seconds=0, microseconds=0, milliseconds=0, minutes=0, hours=0, weeks=0):
        from fractions import Fraction
        parts = ((weeks, 604800000000), (days, 86400000000), (hours, 3600000000), (minutes, 60000000), (seconds, 1000000), (milliseconds, 1000),
                 (microseconds, 1))
        if all(isinstance(v, int) for v, _ in parts):
            us = sum(v * k for v, k in parts)
        else:
            us = round(sum((Fraction(v) * k for v, k in parts), Fraction(0)))
        return cls._us(us)

    @classmethod
    def _us(cls, us):
        self = object.__new__(cls)
        s, u = divmod(us, 1000000)
        d, s = divmod(s, 86400)
        if abs(d) > 999999999:
            raise OverflowError(f"days={d}; must have magnitude <= 999999999")
        self.days, self.seconds, self.microseconds = d, s, u
        return self

    def _tot(self):
        return (self.days * 86400 + self.seconds) * 1000000 + self.microseconds

    def total_seconds(self):
        return self._tot() / 1000000

    def __repr__(self):
        a = [f"{n}={getattr(self, n)}" for n in self.__slots__ if getattr(self, n)]
        return f"datetime.timedelta({', '.join(a) or '0'})"

    def __str__(self):
        h, s = divmod(self.seconds, 3600)
        m, s = divmod(s, 60)
        r = f"{h}:{m:02d}:{s:02d}"
        if self.days:
            r = f"{self.days} day{'' if abs(self.days) == 1 else 's'}, " + r
        return r + (f".{self.microseconds:06d}" if self.microseconds else "")

    def __add__(self, o):
        return timedelta._us(self._tot() + o._tot()) if isinstance(o, timedelta) else NotImplemented
    __radd__ = __add__

    def __sub__(self, o):
        return timedelta._us(self._tot() - o._tot()) if isinstance(o, timedelta) else NotImplemented

    def __rsub__(self, o):
        return timedelta._us(o._tot() - self._tot()) if isinstance(o, timedelta) else NotImplemented

    def __neg__(self):
        return timedelta._us(-self._tot())

    def __pos__(self):
        return self

    def __abs__(self):
        return timedelta._us(abs(self._tot()))

    def __mul__(self, k):
        if isinstance(k, int):
            return timedelta._us(self._tot() * k)
        if isinstance(k, float):
            n, d = k.as_integer_ratio()
            return timedelta._us(_div_round(self._tot() * n, d))
        return NotImplemented
    __rmul__ = __mul__

    def __truediv__(self, o):
        if isinstance(o, timedelta):
            return self._tot() / o._tot()
        if isinstance(o, int):
            return timedelta._us(_div_round(self._tot(), o))
        if isinstance(o, float):
            n, d = o.as_integer_ratio()
            return timedelta._us(_div_round(self._tot() * d, n))
        return NotImplemented

    def __floordiv__(self, o):
        if isinstance(o, timedelta):
            return self._tot() // o._tot()
        return timedelta._us(self._tot() // o) if isinstance(o, int) else NotImplemented

    def __mod__(self, o):
        return timedelta._us(self._tot() % o._tot()) if isinstance(o, timedelta) else NotImplemented

    def __divmod__(self, o):
        return self // o, self % o

    def __eq__(self, o):
        return self._tot() == o._tot() if isinstance(o, timedelta) else NotImplemented

    def __lt__(self, o):
        return self._tot() < o._tot() if isinstance(o, timedelta) else NotImplemented

    def __le__(self, o):
        return self._tot() <= o._tot() if isinstance(o, timedelta) else NotImplemented

    def __gt__(self, o):
        return self._tot() > o._tot() if isinstance(o, timedelta) else NotImplemented

    def __ge__(self, o):
        return self._tot() >= o._tot() if isinstance(o, timedelta) else NotImplemented

    def __hash__(self):
        return hash(self._tot())

    def __bool__(self):
        return self._tot() != 0


def _div_round(a, b):
    q, r = divmod(a, b)
    r *= 2
    if (r > b if b > 0 else r < b) or (r == b and q % 2):
        q += 1
    return q


timedelta.min = timedelta(-999999999)
timedelta.max = timedelta(999999999, 86399, 999999)
timedelta.resolution = timedelta(microseconds=1)


class tzinfo:
    def tzname(self, dt):
        raise NotImplementedError("tzinfo subclass must override tzname()")

    def utcoffset(self, dt):
        raise NotImplementedError("tzinfo subclass must override utcoffset()")

    def dst(self, dt):
        raise NotImplementedError("tzinfo subclass must override dst()")

    def fromutc(self, dt):
        return dt + dt.utcoffset()


class timezone(tzinfo):
    def __init__(self, offset, name=None):
        if not isinstance(offset, timedelta):
            raise TypeError("offset must be a timedelta")
        if not -timedelta(1) < offset < timedelta(1):
            raise ValueError("offset must be a timedelta strictly between -timedelta(hours=24) and timedelta(hours=24), "
                             f"not {offset!r}.")
        self._offset, self._name = offset, name

    def utcoffset(self, dt):
        return self._offset

    def dst(self, dt):
        return None

    def tzname(self, dt):
        if self._name is not None:
            return self._name
        return "UTC" + (_off(self._offset) if self._offset else "")

    def __eq__(self, o):
        return self._offset == o._offset if isinstance(o, timezone) else NotImplemented

    def __hash__(self):
        return hash(self._offset)

    def __repr__(self):
        if self is timezone.utc:
            return "datetime.timezone.utc"
        return f"datetime.timezone({self._offset!r}{'' if self._name is None else ', ' + repr(self._name)})"

    def __str__(self):
        return self.tzname(None)


def _off(d, sep=":"):
    if d is None:
        return ""
    s = "+"
    if d.days < 0:
        s, d = "-", -d
    h, r = divmod(d.seconds, 3600)
    m, r = divmod(r, 60)
    return f"{s}{h:02d}{sep}{m:02d}" + (f"{sep}{r:02d}" if r else "")


timezone.utc = timezone(timedelta(0))
UTC = timezone.utc
timezone.min = timezone(-timedelta(hours=23, minutes=59))
timezone.max = timezone(timedelta(hours=23, minutes=59))


def _strftime(o, fmt, f):
    out = []
    i = 0
    while i < len(fmt):
        c = fmt[i]
        i += 1
        if c != "%" or i >= len(fmt):
            out.append(c)
            continue
        c = fmt[i]
        i += 1
        y, mo, d, h, mi, s, us, tz = f
        wd = (_ord(y, mo, d) + 6) % 7
        yd = _ord(y, mo, d) - _ord(y, 1, 1) + 1
        if c == "z":
            r = _off(o.utcoffset(), "") if hasattr(o, "utcoffset") else ""
        elif c == "Z":
            r = (o.tzname() or "") if hasattr(o, "tzname") else ""
        else:
            simple = {"Y": lambda: str(y), "m": lambda: f"{mo:02d}", "d": lambda: f"{d:02d}", "H": lambda: f"{h:02d}", "M": lambda: f"{mi:02d}",
                      "S": lambda: f"{s:02d}", "f": lambda: f"{us:06d}", "y": lambda: f"{y % 100:02d}", "I": lambda: f"{h % 12 or 12:02d}",
                      "p": lambda: "AM" if h < 12 else "PM", "j": lambda: f"{yd:03d}", "A": lambda: _DAY[wd], "a": lambda: _DAY[wd][:3],
                      "B": lambda: _MON[mo - 1], "b": lambda: _MON[mo - 1][:3], "h": lambda: _MON[mo - 1][:3], "w": lambda: str((wd + 1) % 7),
                      "u": lambda: str(wd + 1), "%": lambda: "%", "e": lambda: f"{d:2d}", "n": lambda: "\n", "t": lambda: "\t",
                      "U": lambda: f"{(yd + 6 - (wd + 1) % 7) // 7:02d}", "W": lambda: f"{(yd + 6 - wd) // 7:02d}",
                      "V": lambda: f"{date(y, mo, d).isocalendar()[1]:02d}", "G": lambda: str(date(y, mo, d).isocalendar()[0]),
                      "s": lambda: str(int(datetime(y, mo, d, h, mi, s, tzinfo=timezone.utc).timestamp())),
                      "c": lambda: _strftime(o, "%a %b %e %H:%M:%S %Y", f), "x": lambda: _strftime(o, "%m/%d/%y", f),
                      "X": lambda: _strftime(o, "%H:%M:%S", f), "D": lambda: _strftime(o, "%m/%d/%y", f), "F": lambda: _strftime(o, "%Y-%m-%d", f),
                      "T": lambda: _strftime(o, "%H:%M:%S", f), "R": lambda: _strftime(o, "%H:%M", f)}.get(c)
            r = simple() if simple else "%" + c
        out.append(r)
    return "".join(out)


class _Cmp:
    __slots__ = ()

    def __lt__(self, o):
        r = self._cmp(o)
        return r if r is NotImplemented else r < 0

    def __le__(self, o):
        r = self._cmp(o)
        return r if r is NotImplemented else r <= 0

    def __gt__(self, o):
        r = self._cmp(o)
        return r if r is NotImplemented else r > 0

    def __ge__(self, o):
        r = self._cmp(o)
        return r if r is NotImplemented else r >= 0


def _sign(a, b):
    return -1 if a < b else 1 if a > b else 0


class IsoCalendarDate(tuple):
    __slots__ = ()

    def __new__(cls, year, week, weekday):
        return tuple.__new__(cls, (year, week, weekday))
    year, week, weekday = (property(lambda s, i=i: s[i]) for i in range(3))

    def __repr__(self):
        return "datetime.IsoCalendarDate(year=%d, week=%d, weekday=%d)" % self


class date(_Cmp):
    def __new__(cls, year, month=None, day=None):
        for v in (year, month, day):
            if not isinstance(v, int):
                raise TypeError(f"'{type(v).__name__}' object cannot be interpreted as an integer")
        if not 1 <= year <= 9999:
            raise ValueError(f"year {year} is out of range")
        if not 1 <= month <= 12:
            raise ValueError("month must be in 1..12")
        if not 1 <= day <= _dim(year, month):
            raise ValueError("day is out of range for month")
        self = object.__new__(cls)
        self._year, self._month, self._day = year, month, day
        return self

    year = property(lambda s: s._year)
    month = property(lambda s: s._month)
    day = property(lambda s: s._day)

    @classmethod
    def fromordinal(cls, n):
        return cls(*_from_ord(n))

    @classmethod
    def today(cls):
        return cls.fromtimestamp(_time.time())

    @classmethod
    def fromtimestamp(cls, t):
        return cls(*_from_ord(int(t // 86400) + 719163))

    @classmethod
    def fromisoformat(cls, s):
        try:
            if len(s) == 8:
                return cls(int(s[:4]), int(s[4:6]), int(s[6:]))
            if len(s) != 10 or s[4] != "-" or s[7] != "-":
                raise ValueError
            return cls(int(s[:4]), int(s[5:7]), int(s[8:]))
        except ValueError:
            raise ValueError(f"Invalid isoformat string: {s!r}") from None

    @classmethod
    def fromisocalendar(cls, y, w, d):
        j4 = _ord(y, 1, 4)
        return cls.fromordinal(j4 - (j4 + 6) % 7 + (w - 1) * 7 + d - 1)

    def toordinal(self):
        return _ord(self._year, self._month, self._day)

    def weekday(self):
        return (self.toordinal() + 6) % 7

    def isoweekday(self):
        return self.toordinal() % 7 or 7

    def isocalendar(self):
        o = self.toordinal()
        y = _from_ord(o + 3 - (o + 6) % 7)[0]
        j4 = _ord(y, 1, 4)
        return IsoCalendarDate(y, (o - (j4 - (j4 + 6) % 7)) // 7 + 1, self.isoweekday())

    def isoformat(self):
        return f"{self._year:04d}-{self._month:02d}-{self._day:02d}"

    def __str__(self):
        return self.isoformat()

    def __repr__(self):
        return f"datetime.{type(self).__qualname__}({self._year}, {self._month}, {self._day})"

    def _f(self):
        return (self._year, self._month, self._day, 0, 0, 0, 0, None)

    def strftime(self, fmt):
        return _strftime(self, fmt, self._f())

    def ctime(self):
        return self.strftime("%a %b %e %H:%M:%S %Y")

    def __format__(self, fmt):
        return self.strftime(fmt) if fmt else str(self)

    def timetuple(self):
        y, m, d, h, mi, s, _, _ = self._f()
        return _time.struct_time((y, m, d, h, mi, s, self.weekday(), self.toordinal() - _ord(y, 1, 1) + 1, -1))

    def replace(self, year=None, month=None, day=None):
        return type(self)(year or self._year, month or self._month, day or self._day)

    def _cmp(self, o):
        if isinstance(o, date) and not isinstance(o, datetime):
            return _sign(self.toordinal(), o.toordinal())
        return NotImplemented

    def __eq__(self, o):
        r = self._cmp(o)
        return r if r is NotImplemented else r == 0

    def __hash__(self):
        return hash(self._f()[:3])

    def __add__(self, o):
        if isinstance(o, timedelta):
            n = self.toordinal() + o.days
            if not 0 < n <= 3652059:
                raise OverflowError("date value out of range")
            return type(self).fromordinal(n)
        return NotImplemented
    __radd__ = __add__

    def __sub__(self, o):
        if isinstance(o, timedelta):
            return self + timedelta(-o.days)
        if isinstance(o, date):
            return timedelta(self.toordinal() - o.toordinal())
        return NotImplemented


date.min = date(1, 1, 1)
date.max = date(9999, 12, 31)
date.resolution = timedelta(1)


def _check_time(h, m, s, us):
    if not 0 <= h <= 23:
        raise ValueError("hour must be in 0..23")
    if not 0 <= m <= 59:
        raise ValueError("minute must be in 0..59")
    if not 0 <= s <= 59:
        raise ValueError("second must be in 0..59")
    if not 0 <= us <= 999999:
        raise ValueError("microsecond must be in 0..999999")


def _fmt_time(h, m, s, us, spec):
    if spec == "auto":
        spec = "microseconds" if us else "seconds"
    try:
        return {"hours": "{0:02d}", "minutes": "{0:02d}:{1:02d}", "seconds": "{0:02d}:{1:02d}:{2:02d}", "milliseconds": "{0:02d}:{1:02d}:{2:02d}.{4:03d}",
                "microseconds": "{0:02d}:{1:02d}:{2:02d}.{3:06d}"}[spec].format(h, m, s, us, us // 1000)
    except KeyError:
        raise ValueError("Unknown timespec value") from None


def _parse_time(t):
    tz = None
    for i, c in enumerate(t):
        if c in "+-Z":
            z = t[i:]
            t = t[:i]
            if z == "Z":
                tz = timezone.utc
            else:
                p = z[1:].replace(":", "")
                d = timedelta(hours=int(p[:2]), minutes=int(p[2:4] or 0), seconds=int(p[4:6] or 0))
                d = -d if z[0] == "-" else d
                tz = timezone(d) if d else timezone.utc
            break
    us = 0
    if "." in t or "," in t:
        t, f = t.replace(",", ".").split(".")
        us = int((f + "000000")[:6])
    p = t.replace(":", "")
    if len(p) not in (2, 4, 6):
        raise ValueError
    return int(p[:2]), int(p[2:4] or 0), int(p[4:6] or 0), us, tz


class time(_Cmp):
    def __new__(cls, hour=0, minute=0, second=0, microsecond=0, tzinfo=None, *, fold=0):
        _check_time(hour, minute, second, microsecond)
        self = object.__new__(cls)
        self.hour, self.minute, self.second, self.microsecond, self.tzinfo, self.fold = hour, minute, second, microsecond, tzinfo, fold
        return self

    @classmethod
    def fromisoformat(cls, s):
        try:
            return cls(*_parse_time(s.removeprefix("T")))
        except ValueError:
            raise ValueError(f"Invalid isoformat string: {s!r}") from None

    def utcoffset(self):
        return None if self.tzinfo is None else self.tzinfo.utcoffset(None)

    def tzname(self):
        return None if self.tzinfo is None else self.tzinfo.tzname(None)

    def isoformat(self, timespec="auto"):
        return _fmt_time(self.hour, self.minute, self.second, self.microsecond, timespec) + _off(self.utcoffset())
    __str__ = isoformat

    def __repr__(self):
        a = [self.hour, self.minute] + ([self.second] if self.second or self.microsecond else []) + ([self.microsecond] if self.microsecond else [])
        return f"datetime.time({', '.join(map(str, a))}{', tzinfo=' + repr(self.tzinfo) if self.tzinfo else ''})"

    def strftime(self, fmt):
        return _strftime(self, fmt, (1900, 1, 1, self.hour, self.minute, self.second, self.microsecond, self.tzinfo))

    def __format__(self, fmt):
        return self.strftime(fmt) if fmt else str(self)

    def replace(self, **k):
        d = dict(hour=self.hour, minute=self.minute, second=self.second, microsecond=self.microsecond, tzinfo=self.tzinfo)
        d.update(k)
        return type(self)(**d)

    def _key(self):
        u = ((self.hour * 60 + self.minute) * 60 + self.second) * 1000000 + self.microsecond
        o = self.utcoffset()
        return u - o._tot() if o else u

    def _cmp(self, o):
        if not isinstance(o, time):
            return NotImplemented
        if (self.tzinfo is None) != (o.tzinfo is None):
            raise TypeError("can't compare offset-naive and offset-aware times")
        return _sign(self._key(), o._key())

    def __eq__(self, o):
        return isinstance(o, time) and (self.tzinfo is None) == (o.tzinfo is None) and self._key() == o._key()

    def __hash__(self):
        return hash(self._key())


time.min = time(0, 0)
time.max = time(23, 59, 59, 999999)
time.resolution = timedelta(microseconds=1)
_time_class = time


class datetime(date):
    def __new__(cls, year, month=None, day=None, hour=0, minute=0, second=0, microsecond=0, tzinfo=None, *, fold=0):
        self = date.__new__(cls, year, month, day)
        _check_time(hour, minute, second, microsecond)
        self.hour, self.minute, self.second, self.microsecond, self.tzinfo, self.fold = hour, minute, second, microsecond, tzinfo, fold
        return self

    @classmethod
    def _from_us(cls, us, tz=None):
        d, us = divmod(us, 86400000000)
        s, us = divmod(us, 1000000)
        if not 0 < d <= 3652059:
            raise OverflowError("date value out of range")
        return cls(*_from_ord(d), s // 3600, s // 60 % 60, s % 60, us, tz)

    def _us(self):
        return ((self.toordinal() * 24 + self.hour) * 60 + self.minute) * 60000000 + self.second * 1000000 + self.microsecond

    @classmethod
    def fromtimestamp(cls, t, tz=None):
        us = t * 1000000 if isinstance(t, int) else _div_round(t.as_integer_ratio()[0] * 1000000, t.as_integer_ratio()[1])
        r = cls._from_us(us + 719163 * 86400000000, tz)
        return r + tz.utcoffset(r) if tz is not None else r

    @classmethod
    def utcfromtimestamp(cls, t):
        return cls.fromtimestamp(t)

    @classmethod
    def now(cls, tz=None):
        r = cls._from_us(_time.time_ns() // 1000 + 719163 * 86400000000, tz)
        return r + tz.utcoffset(r) if tz is not None else r

    @classmethod
    def utcnow(cls):
        return cls.now()

    @classmethod
    def today(cls):
        return cls.now()

    @classmethod
    def combine(cls, d, t, tzinfo=True):
        return cls(d.year, d.month, d.day, t.hour, t.minute, t.second, t.microsecond, t.tzinfo if tzinfo is True else tzinfo)

    @classmethod
    def fromisoformat(cls, s):
        if not isinstance(s, str):
            raise TypeError("fromisoformat: argument must be str")
        try:
            n = 10 if s[4:5] == "-" else 8
            d = date.fromisoformat(s[:n])
            return cls(d.year, d.month, d.day, *(_parse_time(s[n + 1:]) if len(s) > n else ()))
        except ValueError:
            raise ValueError(f"Invalid isoformat string: {s!r}") from None

    @classmethod
    def strptime(cls, s, fmt):
        import re
        pats = {"Y": r"(?P<Y>\d{4})", "m": r"(?P<m>1[0-2]|0[1-9]|[1-9])", "d": r"(?P<d>3[01]|[12]\d|0[1-9]|[1-9]| [1-9])", "H": r"(?P<H>2[0-3]|[01]\d|\d)",
                "M": r"(?P<M>[0-5]\d|\d)", "S": r"(?P<S>6[01]|[0-5]\d|\d)", "f": r"(?P<f>\d{1,6})", "y": r"(?P<y>\d\d)", "j": r"(?P<j>\d{1,3})",
                "I": r"(?P<I>1[0-2]|0[1-9]|[1-9])", "p": r"(?P<p>[AaPp][Mm])", "z": r"(?P<z>[+-]\d\d:?[0-5]\d(?::?[0-5]\d)?|Z)", "Z": r"(?P<Z>UTC|GMT)",
                "B": "(?P<B>" + "|".join(_MON) + ")", "b": "(?P<b>" + "|".join(m[:3] for m in _MON) + ")", "A": "(?P<A>" + "|".join(_DAY) + ")",
                "a": "(?P<a>" + "|".join(d[:3] for d in _DAY) + ")", "%": "%"}
        full = fmt.replace("%T", "%H:%M:%S").replace("%F", "%Y-%m-%d").replace("%D", "%m/%d/%y").replace("%R", "%H:%M")
        rx = []
        i = 0
        while i < len(full):
            if full[i] == "%" and i + 1 < len(full):
                if full[i + 1] not in pats:
                    raise ValueError(f"'{full[i + 1]}' is a bad directive in format {fmt!r}")
                rx.append(pats[full[i + 1]])
                i += 2
            elif full[i].isspace():
                rx.append(r"\s+")
                while i < len(full) and full[i].isspace():
                    i += 1
            else:
                rx.append(re.escape(full[i]))
                i += 1
        m = re.match("".join(rx), s, re.IGNORECASE)
        if m is None:
            raise ValueError(f"time data {s!r} does not match format {fmt!r}")
        if m.end() != len(s):
            raise ValueError(f"unconverted data remains: {s[m.end():]}")
        g = {k: v for k, v in m.groupdict().items() if v is not None}
        y = int(g.get("Y", 1900))
        if "y" in g:
            y = int(g["y"]) + (2000 if int(g["y"]) < 69 else 1900)
        mo = int(g.get("m", 1))
        names = [x.lower() for x in _MON]
        if "B" in g:
            mo = names.index(g["B"].lower()) + 1
        if "b" in g:
            mo = [x[:3] for x in names].index(g["b"].lower()) + 1
        d = int(g.get("d", 1))
        if "j" in g:
            y, mo, d = _from_ord(_ord(y, 1, 1) + int(g["j"]) - 1)
        h = int(g.get("H", 0))
        if "I" in g:
            h = int(g["I"]) % 12 + (12 if g.get("p", "am").lower() == "pm" else 0)
        tz = _parse_time("00" + g["z"])[4] if "z" in g else None
        if "Z" in g:
            tz = None
        return cls(y, mo, d, h, int(g.get("M", 0)), int(g.get("S", 0)), int((g.get("f", "0") + "000000")[:6]), tz)

    def date(self):
        return date(self._year, self._month, self._day)

    def time(self):
        return _time_class(self.hour, self.minute, self.second, self.microsecond)

    def timetz(self):
        return _time_class(self.hour, self.minute, self.second, self.microsecond, self.tzinfo)

    def utcoffset(self):
        return None if self.tzinfo is None else self.tzinfo.utcoffset(self)

    def tzname(self):
        return None if self.tzinfo is None else self.tzinfo.tzname(self)

    def dst(self):
        return None if self.tzinfo is None else self.tzinfo.dst(self)

    def _utc(self):
        o = self.utcoffset()
        return self._us() - (o._tot() if o else 0)

    def timestamp(self):
        return (self._utc() - 719163 * 86400000000) / 1000000

    def utctimetuple(self):
        return type(self)._from_us(self._utc()).timetuple()

    def astimezone(self, tz=None):
        tz = tz or timezone.utc
        r = type(self)._from_us(self._utc(), tz)
        return r + tz.utcoffset(r)

    def replace(self, year=None, month=None, day=None, hour=None, minute=None, second=None, microsecond=None, tzinfo=True, *, fold=None):
        p = lambda a, b: b if a is None else a
        return type(self)(p(year, self._year), p(month, self._month), p(day, self._day), p(hour, self.hour), p(minute, self.minute),
                          p(second, self.second), p(microsecond, self.microsecond), self.tzinfo if tzinfo is True else tzinfo)

    def _f(self):
        return (self._year, self._month, self._day, self.hour, self.minute, self.second, self.microsecond, self.tzinfo)

    def isoformat(self, sep="T", timespec="auto"):
        return date.isoformat(self) + sep + _fmt_time(self.hour, self.minute, self.second, self.microsecond, timespec) + _off(self.utcoffset())

    def __str__(self):
        return self.isoformat(" ")

    def __repr__(self):
        a = [self._year, self._month, self._day, self.hour, self.minute, self.second, self.microsecond]
        if a[-1] == 0:
            a.pop()
            if a[-1] == 0:
                a.pop()
        return f"datetime.{type(self).__qualname__}({', '.join(map(str, a))}{', tzinfo=' + repr(self.tzinfo) if self.tzinfo is not None else ''})"

    def _cmp(self, o):
        if not isinstance(o, datetime):
            if isinstance(o, date):
                raise TypeError(f"can't compare {type(self).__name__} to {type(o).__name__}")
            return NotImplemented
        if (self.utcoffset() is None) != (o.utcoffset() is None):
            raise TypeError("can't compare offset-naive and offset-aware datetimes")
        return _sign(self._utc(), o._utc())

    def __eq__(self, o):
        if not isinstance(o, datetime):
            return NotImplemented
        return (self.utcoffset() is None) == (o.utcoffset() is None) and self._utc() == o._utc()

    def __hash__(self):
        return hash(self._utc())

    def __add__(self, o):
        if isinstance(o, timedelta):
            return type(self)._from_us(self._us() + o._tot(), self.tzinfo)
        return NotImplemented
    __radd__ = __add__

    def __sub__(self, o):
        if isinstance(o, timedelta):
            return self + -o
        if isinstance(o, datetime):
            if (self.utcoffset() is None) != (o.utcoffset() is None):
                raise TypeError("can't subtract offset-naive and offset-aware datetimes")
            return timedelta._us(self._utc() - o._utc())
        return NotImplemented


datetime.min = datetime(1, 1, 1)
datetime.max = datetime(9999, 12, 31, 23, 59, 59, 999999)
datetime.resolution = timedelta(microseconds=1)
