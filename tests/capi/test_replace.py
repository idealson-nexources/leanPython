import replace, time, datetime, math, json, os, operator, itertools
from replace import flags, by_hand
D, T = datetime.date, datetime.datetime
fs = [time.time, time.time_ns, time.gmtime, time.localtime, time.strftime, time.sleep, time.clock_gettime, D.today, T.now, T.utcnow, T.fromtimestamp, D.fromisoformat,
      len, print, sorted, isinstance, getattr, vars, max, divmod, math.sqrt, math.gcd, math.dist, os.getpid, os.open, operator.add, list.append, list.sort, list.pop, dict.get, dict.pop, dict.keys,
      dict.update, dict.fromkeys, str.join, str.split, str.encode, str.format, str.upper, bytes.fromhex, bytes.maketrans, int.from_bytes, int.to_bytes, float.fromhex, set.add, object.__reduce__,
      [].append, {}.get, "".join, b"".hex, replace.own]
for f in fs: print(*flags(f))
print(by_hand(len, None, ("abc",)), by_hand(str.upper, "abc", ()), by_hand(str.split, "a b c", (), {"maxsplit": 1}), by_hand(str.join, "-", ("abc",)), by_hand([3].pop, None, ()))
print(by_hand(math.gcd, None, (12, 18, 30)), by_hand(dict.get, {1: 2}, (1,)), by_hand(sorted, None, ([3, 1, 2],), {"reverse": True}), by_hand(D.fromisoformat, D, ("2026-12-26",)))
print(by_hand(time.gmtime, None, (0,))[:6], by_hand(T.now, T, (), {"tz": datetime.timezone.utc}).tzinfo, by_hand(D.today, D, ()) == D.today(), by_hand(time.time, None, ()) > 1e9)
for f, a in ((str.join, ("-", (1,))), (math.gcd, (None, ("x",))), (time.gmtime, (None, ("x",)))):
    try: print(by_hand(f, *a))
    except TypeError as e: print(e)

def show(*a): print("called", *[type(x).__name__ if isinstance(x, type) else x for x in a]); return "other"
now, sleep, today, join = time.time, time.sleep, D.today, str.join
for f in (time.time, time.sleep, time.gmtime, T.now, math.gcd): replace.replace(f, show)
print(time.time(), now(), time.sleep(3), sleep(4), time.gmtime(), time.gmtime(5), T.now(), T.now(None), T.now(tz=None), math.gcd(), math.gcd(6, 4), list(map(math.gcd, [8], [6])))
class Sub(T): pass
print(Sub.now(), json.dumps([now()]), by_hand(time.sleep, None, (9,)))
for f in (lambda: time.time(1), lambda: time.sleep(), lambda: time.sleep(1, 2), lambda: time.gmtime(a=1), lambda: math.gcd(a=1), lambda: time.time(a=1)):
    try: print(f())
    except TypeError as e: print(e)
def bad(*a): raise KeyError(*a)
replace.restore()
print(time.time() > 1e9, now() > 1e9, time.gmtime(5)[:6], type(T.now()).__name__, math.gcd(6, 4), sleep(0))
for f in (len, list.count, str.split, D.today, replace.own, dict.keys, itertools.count().__reduce__): replace.replace(f, show) if f is not dict.keys else None
x = []
a = len("abc"), len([1]), x.count(1), [].count(2), "a b".split(), "a b".split(None, 1), D.today(), today(), replace.own(7), Sub.today()
replace.restore()
print(a, x.count(1), len(x), "a b".split(), replace.own(7), type(today()).__name__)
replace.replace(math.sqrt, bad)
try: math.sqrt(4)
except KeyError as e: print("KeyError", e)
replace.restore(); print(math.sqrt(4))
