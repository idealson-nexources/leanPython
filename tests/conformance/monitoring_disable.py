"""Events that a tool had enough of at some places: the others are still told, and all again after restart_events()."""
import itertools
import sys
import threading

M = sys.monitoring
E = M.events
NAMES = {getattr(E, n): n for n in dir(E) if n.isupper() and n != "NO_EVENTS"}
seen = []
FILE = __file__


def callback(tool, event, answer):
    def f(code, *args):
        if code.co_filename != FILE or code.co_name in ("on", "off", "show", "callback", "f", "<module>"):
            return M.DISABLE if event < E.STOP_ITERATION else None
        shown = [code.co_name, *(a if isinstance(a, (int, str, type(None))) else type(a).__name__ for a in args)]
        if event == E.LINE:
            shown[1] -= code.co_firstlineno
        seen.append((tool, NAMES[event], *shown))
        return answer(code, args) if callable(answer) else answer
    return f


def on(tool, events, answer=M.DISABLE, code=None):
    if M.get_tool(tool) is None:
        M.use_tool_id(tool, f"tool {tool}")
    for e in NAMES:
        if events & e:
            M.register_callback(tool, e, callback(tool, e, answer if e < E.STOP_ITERATION else None))
    if code:
        M.set_local_events(tool, code, events)
    else:
        M.set_events(tool, events)


def off(*codes):
    for t in range(6):
        if M.get_tool(t) is not None:
            M.set_events(t, 0)
            for c in codes:
                M.set_local_events(t, c, 0)
            for e in NAMES:
                M.register_callback(t, e, None)
            M.free_tool_id(t)
    M.restart_events()


def show(title):
    print("--", title, len(seen))
    for s in seen:
        print("  ", *s)
    seen.clear()


def branches(n):
    r = []
    for i in range(n):
        if i % 3 == 2:
            r.append(i)
        elif i > 5:
            r.append(-i)
    while n > 7:
        n -= 1
    return r


def gen(n):
    for i in range(n):
        x = yield i
        if x:
            yield x
    return n


def use(n, send=None):
    g = gen(n)
    r = [next(g)]
    if send:
        r.append(g.send(send))
    r.extend(g)
    return r


def fails(n):
    try:
        if n:
            raise KeyError(n)
        return 1
    except KeyError:
        return 2
    finally:
        n = 0


def outer(f, *a):
    x = f(*a)
    y = f(*a)
    return x, y


def one(n): return [i for i in range(n)]


ALL = E.PY_START | E.PY_RETURN | E.LINE | E.BRANCH | E.JUMP | E.PY_YIELD | E.PY_RESUME

# each set of events, from all code and from one code object; code not reached yet is told later
for events in (E.PY_START, E.LINE, E.BRANCH, E.JUMP, E.PY_RETURN, E.LINE | E.BRANCH, ALL):
    for local in (False, True):
        on(1, events, code=branches.__code__ if local else None)
        for n in (0, 2, 2, 4, 4, 9, 9, 9):
            branches(n)
            seen.append(("called with", n))
        M.restart_events()
        branches(4)
        off(branches.__code__)
        show(f"branches {events} {local}")

for events in (E.PY_START, E.PY_YIELD, E.PY_RESUME, E.PY_RETURN, ALL, ALL | E.STOP_ITERATION):
    on(2, events)
    for a in ((1,), (3,), (3,), (3, 7), (3, 7)):
        use(*a)
        seen.append(("used", *a))
    off()
    show(f"generator {events}")

# two tools, of which one has enough
on(1, E.LINE | E.PY_START)
on(3, E.LINE | E.PY_START, None)
fails(0), fails(0), fails(1)
M.set_events(3, 0)
fails(1), fails(1)
M.set_events(3, E.LINE)
fails(1)
off()
show("two tools")

# another event is wanted from code that had enough of the first
on(1, E.PY_START)
fails(0), fails(1), fails(1)
on(1, E.PY_START | E.LINE)
fails(0), fails(1), fails(1)
on(4, E.PY_RETURN, code=fails.__code__)
fails(1), fails(1)
M.set_events(1, E.PY_START)
fails(0)
off(fails.__code__)
show("more events")

# RAISE and its kind cannot be disabled
on(1, E.PY_START | E.RAISE | E.PY_UNWIND | E.EXCEPTION_HANDLED)
fails(1), fails(1), fails(0)
off()
show("exceptions")


# asked for again, or for the first time, from code that runs deep in the calls
def again(n):
    if n == 0:
        M.restart_events()
        return 0
    r = again(n - 1)
    return r + 1


on(1, E.LINE)
again(2), again(2)
seen.append(("---",))
again(3)
off()
show("restart from below")


def begins(n):
    if n == 0:
        on(1, E.LINE | E.PY_START)
        return 0
    r = begins(n - 1)
    r += 1
    return r


begins(3)
begins(1)
off()
show("begins below")


def ends(n):
    if n == 0:
        M.set_events(1, 0)
        return 0
    r = ends(n - 1)
    return r + 1


on(1, E.LINE | E.PY_START)
ends(2), ends(2)
off()
show("ends below")

# the callback asks for events of the code that begins, and only once
on(1, E.PY_START, lambda c, a: (M.set_local_events(1, c, E.LINE | E.BRANCH), M.DISABLE)[1])
M.register_callback(1, E.LINE, callback(1, E.LINE, M.DISABLE))
M.register_callback(1, E.BRANCH, callback(1, E.BRANCH, M.DISABLE))
for n in (1, 1, 3, 3, 8, 8):
    branches(n)
    seen.append(("called with", n))
off(branches.__code__)
show("events asked for by the callback")

# quiet code called by code that is watched, and the reverse
on(1, E.LINE)
outer(one, 2), outer(one, 2)
outer(fails, 0), outer(fails, 1)
off()
on(3, E.LINE | E.PY_START, None, code=one.__code__)
outer(one, 2), outer(fails, 1), outer(one, 1)
off(one.__code__)
show("callers")

# another thread asks again, and asks for more
steps = [threading.Event() for _ in range(6)]


def waits():
    for i in range(0, 6, 2):
        steps[i].set()
        steps[i + 1].wait()
        fails(0)
    return 1


on(1, E.LINE)
waits_ = threading.Thread(target=waits)
fails(0), fails(0)
waits_.start()
steps[0].wait()
steps[1].set()
steps[2].wait()
M.restart_events()
steps[3].set()
steps[4].wait()
M.set_events(1, E.LINE | E.PY_START)
M.register_callback(1, E.PY_START, callback(1, E.PY_START, M.DISABLE))
steps[5].set()
waits_.join()
off()
show("threads")

# what follows the calls and the exceptions of other code goes on
on(1, E.LINE)


def through(n):
    r = 0
    for k in range(n):
        try:
            r += len(sorted(range(3), key=lambda x: fails(x) and -x))
            r += fails(k)
            if k == 2:
                r += int("x")
        except ValueError:
            r += 100
    return r


for n in (1, 2, 2, 3, 3):
    through(n)
    seen.append(("called with", n))
off()
show("callbacks of native functions")
