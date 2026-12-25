# repr, text, copy and pickle of datetime and time with fold and a time zone.
import copy, pickle, zoneinfo
from datetime import *
class Z(tzinfo):
    def utcoffset(self, d): return timedelta(hours=1 + (d.fold if d else 0))
    def dst(self, d): return timedelta(0)
    def tzname(self, d): return "Z"
    def __repr__(self): return "Z()"
class D(datetime): pass
class T(time): pass
for tz in (None, timezone.utc, timezone(timedelta(hours=-3, seconds=7)), timezone(timedelta(hours=2), "é"), Z(), zoneinfo.ZoneInfo("Europe/Paris")):
    for fold in (0, 1):
        for us in ((0, 0), (5, 0), (0, 7), (5, 7)):
            for x in (datetime(2024, 10, 27, 2, 30, *us, tzinfo=tz, fold=fold), time(2, 30, *us, tzinfo=tz, fold=fold), D(2024, 10, 27, 2, 30, *us, tz, fold=fold), T(2, 30, *us, tz, fold=fold)):
                y = pickle.loads(pickle.dumps(x)); print(repr(x), str(x), x.isoformat(), repr(copy.copy(x)), repr(y), y.fold, repr(x.replace(fold=1 - fold)), x.utcoffset(), x == y)
                if isinstance(x, datetime): print(repr(x.timetz()), repr(x.time()), repr(x + timedelta(1)), tz and repr(x.astimezone(timezone.utc)), tz and x.timestamp())
