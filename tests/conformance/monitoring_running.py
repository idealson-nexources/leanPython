"""What tools are told of code that already runs when they begin, begin again or restart: in this thread, in another one, in generators that wait."""
import sys, threading, time
M = sys.monitoring; E = M.events
NAMES = {getattr(E, n): n for n in dir(E) if n.isupper() and n != "NO_EVENTS"}
ALL = E.PY_START | E.PY_RETURN | E.LINE | E.BRANCH | E.JUMP | E.PY_YIELD | E.PY_RESUME
seen = []
watch = set()
def watched(f): watch.add(f.__code__); return f
def cb(e, answer):
    def f(c, *a):
        if c in watch and not (e == E.JUMP and c.co_name == "boom"): seen.append((c.co_name, NAMES[e], *(x - c.co_firstlineno if e == E.LINE else x if isinstance(x, (int, str)) else type(x).__name__ for x in a)))
        return answer
    return f
def on(events, answer=None):
    if not M.get_tool(1): M.use_tool_id(1, "a")
    for e in NAMES:
        if e & events: M.register_callback(1, e, cb(e, answer if e < E.STOP_ITERATION else None))
    M.set_events(1, events)
def off(): M.set_events(1, 0); M.restart_events()
def show(t):
    print("--", t)
    for s in seen: print("  ", *s)
    seen.clear()
@watched
def gen(n):
    for i in range(n):
        x = yield i
        if i == 1:
            continue
        y = 1
    while n:
        n -= 1
    return n
@watched
def deep(n, f):
    if n == 0:
        f()
        return 0
    r = deep(n - 1, f)
    for k in range(2):
        r += k
    if r > 100:
        r = 0
    return r + 1
@watched
def boom(n, f):
    if n == 0:
        f()
        raise KeyError(1)
    try:
        boom(n - 1, f)
    except KeyError:
        if n == 2:
            raise
        n = 4
    finally:
        n = 3
    return n
for ans, name in ((None, "all"), (M.DISABLE, "disable")):
    for ev, en in ((ALL, "ALL"), (E.LINE, "LINE"), (E.PY_RETURN, "PY_RETURN"), (E.BRANCH | E.JUMP, "BRANCH")):
        g = gen(3); next(g); h = gen(3); next(h); k = gen(3)
        on(ev, ans); list(g); next(h); list(h); list(k); off(); show(f"generators {name} {en}")
        deep(3, lambda: on(ev, ans)); deep(2, int); off(); show(f"deep {name} {en}")
        try: boom(3, lambda: on(ev, ans))
        except KeyError: pass
        off(); show(f"boom {name} {en}")
        on(ev, ans); deep(2, int); deep(3, M.restart_events); deep(2, int); off(); show(f"deep restart {name} {en}")
# another thread
def other(f, act):
    a, b = threading.Event(), threading.Event()
    def stop(): a.set(); b.wait()
    t = threading.Thread(target=f, args=(stop,)); t.start(); a.wait(); act(); b.set(); t.join()
for ans, name in ((None, "all"), (M.DISABLE, "disable")):
    other(lambda s: deep(3, s), lambda: on(ALL, ans)); off(); show(f"thread begins {name}")
    on(ALL, ans); deep(2, int); seen.clear(); other(lambda s: deep(3, s), M.restart_events); off(); show(f"thread restart {name}")
    on(ALL, ans); other(lambda s: deep(3, s), lambda: M.set_events(1, 0)); off(); show(f"thread ends {name}")
    if ans: other(lambda s: deep(3, s), lambda: (on(0), M.use_tool_id(2, "b") if not M.get_tool(2) else 0, M.register_callback(2, E.LINE, cb(E.LINE, ans)), M.set_local_events(2, deep.__code__, E.LINE))); M.set_local_events(2, deep.__code__, 0); show("thread local")
# a loop without calls, in another thread
@watched
def loop(o):
    n = 0
    while o[0]:
        n += 1
    n = -1
    return n
def spins(act):
    o = [1]; t = threading.Thread(target=loop, args=(o,)); t.start(); time.sleep(.05); act(); time.sleep(.1); o[0] = 0; t.join()
    print(sorted(set(seen))); seen.clear()
spins(lambda: on(E.LINE, M.DISABLE)); off()
on(E.LINE, M.DISABLE); loop([0]); seen.clear(); spins(M.restart_events); off()
on(E.LINE | E.PY_RETURN, M.DISABLE); loop([0]); seen.clear(); spins(lambda: (M.set_events(1, 0), M.set_events(1, E.LINE))); off()
