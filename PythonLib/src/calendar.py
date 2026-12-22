import datetime
import enum

month_name = ["", "January", "February", "March", "April", "May", "June", "July", "August", "September", "October", "November", "December"]
month_abbr = [m[:3] for m in month_name]
day_name = ["Monday", "Tuesday", "Wednesday", "Thursday", "Friday", "Saturday", "Sunday"]
day_abbr = [d[:3] for d in day_name]
Day = enum.global_enum(enum.IntEnum("Day", [d.upper() for d in day_name], start=0, module=__name__))
Month = enum.global_enum(enum.IntEnum("Month", [m.upper() for m in month_name[1:]], module=__name__))
_first = 0


class IllegalMonthError(ValueError):
    def __init__(self, month):
        self.month = month

    def __str__(self):
        return f"bad month number {self.month!r}; must be 1-12"


def isleap(y):
    return y % 4 == 0 and (y % 100 != 0 or y % 400 == 0)


def leapdays(a, b):
    a -= 1
    b -= 1
    return b // 4 - a // 4 - (b // 100 - a // 100) + b // 400 - a // 400


def weekday(y, m, d):
    if not 1 <= y <= 9999:
        y = 2000 + y % 400
    return Day(datetime.date(y, m, d).weekday())


def monthrange(y, m):
    if not 1 <= m <= 12:
        raise IllegalMonthError(m)
    return weekday(y, m, 1), [31, 28 + isleap(y), 31, 30, 31, 30, 31, 31, 30, 31, 30, 31][m - 1]


class Calendar:
    def __init__(self, firstweekday=0):
        self.firstweekday = firstweekday

    def getfirstweekday(self):
        return self.firstweekday % 7

    def setfirstweekday(self, d):
        self.firstweekday = d

    def iterweekdays(self):
        return iter([(self.firstweekday + i) % 7 for i in range(7)])

    def itermonthdays(self, y, m):
        first, n = monthrange(y, m)
        before = (first - self.firstweekday) % 7
        yield from [0] * before
        yield from range(1, n + 1)
        yield from [0] * (-(before + n) % 7)

    def itermonthdays2(self, y, m):
        for i, d in enumerate(self.itermonthdays(y, m), self.firstweekday):
            yield d, i % 7

    def itermonthdates(self, y, m):
        first, n = monthrange(y, m)
        before = (first - self.firstweekday) % 7
        d = datetime.date(y, m, 1) - datetime.timedelta(before)
        for i in range(before + n + -(before + n) % 7):
            yield d + datetime.timedelta(i)

    def _weeks(self, it):
        x = list(it)
        return [x[i:i + 7] for i in range(0, len(x), 7)]

    def monthdatescalendar(self, y, m):
        return self._weeks(self.itermonthdates(y, m))

    def monthdayscalendar(self, y, m):
        return self._weeks(self.itermonthdays(y, m))

    def monthdays2calendar(self, y, m):
        return self._weeks(self.itermonthdays2(y, m))


class TextCalendar(Calendar):
    def formatweekheader(self, w):
        return " ".join((day_name if w >= 9 else day_abbr)[i][:w].center(w) for i in self.iterweekdays())

    def formatweek(self, week, w):
        return " ".join(("" if d == 0 else "%2i" % d).center(w) for d, _ in week)

    def formatmonthname(self, y, m, w, withyear=True):
        return (month_name[m] + (f" {y}" if withyear else "")).center(w)

    def formatmonth(self, y, m, w=0, l=0):
        w, l = max(2, w), max(1, l)
        lines = [self.formatmonthname(y, m, 7 * (w + 1) - 1).rstrip(), self.formatweekheader(w).rstrip()]
        lines += [self.formatweek(x, w).rstrip() for x in self.monthdays2calendar(y, m)]
        return "".join(x + "\n" * l for x in lines)

    def prmonth(self, y, m, w=0, l=0):
        print(self.formatmonth(y, m, w, l), end="")

    def formatyear(self, y, w=2, l=1, c=6, m=3):
        w, l, c = max(2, w), max(1, l), max(2, c)
        width = (w + 1) * 7 - 1
        row = lambda xs: (" " * c).join(x.center(width) for x in xs).rstrip()
        out = [str(y).center(width * m + c * (m - 1)).rstrip() + "\n" * l]
        for i in range(1, 13, m):
            ms = range(i, min(i + m, 13))
            weeks = [self.monthdays2calendar(y, k) for k in ms]
            out += ["\n" * l, row(month_name[k] for k in ms) + "\n" * l, row(self.formatweekheader(w) for _ in ms) + "\n" * l]
            for j in range(max(map(len, weeks))):
                out.append(row(self.formatweek(x[j], w) if j < len(x) else "" for x in weeks) + "\n" * l)
        return "".join(out)

    def pryear(self, y, w=0, l=0, c=6, m=3):
        print(self.formatyear(y, w, l, c, m), end="")


_c = TextCalendar()
firstweekday, setfirstweekday = _c.getfirstweekday, _c.setfirstweekday
monthcalendar, month, prmonth, calendar, prcal = _c.monthdayscalendar, _c.formatmonth, _c.prmonth, _c.formatyear, _c.pryear


def timegm(t):
    return (datetime.date(t[0], t[1], 1).toordinal() - 719163 + t[2] - 1) * 86400 + t[3] * 3600 + t[4] * 60 + t[5]
