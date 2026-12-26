"""An event that a tool wants again, after it did not: told again where the tool had enough of it, if the code was looked at in between."""
import sys
import threading
M = sys.monitoring; E = M.events
def f(n=0):
    x = 1
    return x
seen = []
M.use_tool_id(1, "a")
for e in (E.LINE, E.PY_START, E.BRANCH): M.register_callback(1, e, lambda c, *a, e=e: (seen.append((e, a[0])) if c is f.__code__ else 0, M.DISABLE)[1])
def go(t): f(); print(t, seen); seen.clear()
C = f.__code__
M.set_local_events(1, C, E.LINE); go("local"); go("again")
M.set_local_events(1, C, 0); M.set_local_events(1, C, E.LINE); go("off, on")
M.set_local_events(1, C, 0); go("off, run"); M.set_local_events(1, C, E.LINE); go("on")
M.set_local_events(1, C, E.LINE | E.PY_START); go("more"); M.set_local_events(1, C, E.LINE); go("less"); M.set_local_events(1, C, E.LINE | E.PY_START); go("more again")
M.set_local_events(1, C, 0)
M.set_events(1, E.LINE); go("global"); go("again")
M.set_events(1, 0); M.set_events(1, E.LINE); go("off, on")
M.set_events(1, 0); go("off, run"); M.set_events(1, E.LINE); go("on")
M.set_local_events(1, C, E.LINE); go("local too"); M.set_events(1, 0); go("local only"); M.set_local_events(1, C, 0); M.set_events(1, E.LINE); go("global only")
M.set_events(1, E.PY_START); go("other"); M.set_events(1, E.PY_START | E.LINE); go("both"); M.free_tool_id(1); go("free")

# code that runs gets each change at once, in another thread too
M.use_tool_id(1, "a")
steps = [threading.Event() for _ in range(4)]
def g(n):
    if n:
        M.set_events(1, 0)
        M.set_events(1, E.LINE)
    else:
        steps[0].set()
        steps[1].wait()
    y = 2
    return y
M.register_callback(1, E.LINE, lambda c, l: (seen.append(l) if c is g.__code__ else 0, M.DISABLE)[1])
def show(t): print(t, seen); seen.clear()
M.set_events(1, E.LINE)
g(1); show("running"); g(1); show("again")
t = threading.Thread(target=g, args=(0,)); t.start(); steps[0].wait()
seen.clear()
M.set_events(1, 0); M.set_events(1, E.LINE)
steps[1].set(); t.join(); show("thread")
M.set_events(1, 0); M.free_tool_id(1)
