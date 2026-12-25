"""_lsprof.Profiler: a timer that uses the profiler, threads, options when it is refused"""
import _lsprof, sys, threading, cProfile
def show(p, *names):
    out = {}
    for e in p.getstats():
        n = e.code if isinstance(e.code, str) else e.code.co_name
        if n in names or not names: out[n] = (e.callcount, e.reccallcount, None if e.calls is None else sorted((c.code if isinstance(c.code, str) else c.code.co_name, c.callcount) for c in e.calls))
    return sorted(out.items())
hook = []
sys.unraisablehook = lambda u: hook.append((type(u.exc_value).__name__, str(u.exc_value)))
# None as a timer
p = _lsprof.Profiler(None)
def f(): return 1
p.enable(); f(); p.disable(); print("None:", show(p, "f"), hook[:1]); hook.clear()
# the timer clears, disables, changes the profiler
def timer():
    for m in "clear", "disable":
        try: getattr(p, m)(); print("no error", m)
        except Exception as e: seen.add((m, type(e).__name__, str(e)))
    return 1.0
seen = set()
p = _lsprof.Profiler(timer); p.enable(); f(); p.disable(); print("timer:", show(p, "f"), sorted(seen))
def timer():
    global n
    n += 1
    if n == 3: p.__init__(None)
    return n * 1.0
n = 0
p = _lsprof.Profiler(timer); p.enable(); f(); f(); p.disable(); print("init:", show(p, "f"), hook[:1], n); hook.clear()
# getstats in the timer
def timer():
    got.append(len(p.getstats())); return 1.0
got = []
p = _lsprof.Profiler(timer); p.enable(); f(); p.disable(); print("getstats:", got)
# other threads
def g(): return 2
def work():
    for i in range(50): g()
p = _lsprof.Profiler(); p.enable()
ts = [threading.Thread(target=work) for i in range(3)]
for t in ts: t.start()
for t in ts: t.join()
p.disable(); print("threads:", show(p, "g", "work"))
# started from a thread
p = _lsprof.Profiler(); t = threading.Thread(target=p.enable); t.start(); t.join()
g(); p.disable(); print("enabled elsewhere:", show(p, "g"))
# subcalls kept after an error
p = _lsprof.Profiler(); q = _lsprof.Profiler(); p.enable()
try: q.enable(subcalls=False, builtins=False)
except ValueError as e: print(e)
p.disable()
def h(): return len(str(g()))
q.enable(); h(); q.disable(); print("options:", show(q, "h", "g", "<len>", "<built-in method builtins.len>"))
class B:
    def __bool__(self): q.disable(); return True
q = _lsprof.Profiler(); q.enable(); q.enable
try: q.enable(B(), True)
except ValueError as e: print(e)
q.disable()
try: q.enable(B(), True); g(); q.disable(); print(show(q, "g"))
except ValueError as e: print(e)
