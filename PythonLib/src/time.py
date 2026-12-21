"""Time access."""
from _time import time_ns, monotonic_ns, sleep

timezone = altzone = daylight = 0
tzname = ("UTC", "UTC")
CLOCK_MONOTONIC, CLOCK_REALTIME = 1, 0
perf_counter_ns = process_time_ns = monotonic_ns


def time():
    return time_ns() / 1000000000


def monotonic():
    return monotonic_ns() / 1000000000


perf_counter = process_time = thread_time = monotonic


class struct_time(tuple):
    _names = ("tm_year", "tm_mon", "tm_mday", "tm_hour", "tm_min", "tm_sec", "tm_wday", "tm_yday", "tm_isdst")

    def __getattr__(self, n):
        if n == "tm_zone":
            return "UTC"
        if n in self._names:
            return self[self._names.index(n)]
        raise AttributeError(n)

    def __repr__(self):
        return "time.struct_time(" + ", ".join(f"{n}={v}" for n, v in zip(self._names, self)) + ")"


def gmtime(secs=None):
    from datetime import datetime, timezone as tz
    return datetime.fromtimestamp(time() if secs is None else secs, tz.utc).utctimetuple()


localtime = gmtime


def mktime(t):
    from datetime import datetime, timezone as tz
    return datetime(*t[:6], tzinfo=tz.utc).timestamp()


def strftime(fmt, t=None):
    from datetime import datetime
    return datetime(*(t or localtime())[:6]).strftime(fmt)


def strptime(s, fmt="%a %b %d %H:%M:%S %Y"):
    from datetime import datetime
    return datetime.strptime(s, fmt).timetuple()


def asctime(t=None):
    return strftime("%a %b %e %H:%M:%S %Y", t)


def ctime(secs=None):
    return asctime(gmtime(secs))
