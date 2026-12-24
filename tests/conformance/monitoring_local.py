"""Events that a tool wants from one code object only (sys.monitoring.set_local_events)."""
import gc
import sys
import threading
import weakref

m = sys.monitoring
E = m.events
T = 3
m.use_tool_id(T, "local")
log = []
LOCAL = ["PY_START", "PY_RESUME", "PY_RETURN", "PY_YIELD", "CALL", "LINE", "JUMP", "BRANCH", "STOP_ITERATION"]


def short(v):
    if callable(v):
        return getattr(v, "__name__", "?")
    if hasattr(v, "co_name"):
        return "code " + v.co_name
    return "MISSING" if v is m.MISSING else repr(v)


def teller(name):
    def told(code, *rest):
        first = code.co_firstlineno
        if name == "LINE":
            log.append((name, code.co_name, rest[0] - first))
        else:
            log.append((name, code.co_name, rest[0], *map(short, rest[1:])))
    return told


for name in LOCAL + ["C_RETURN", "C_RAISE"]:
    m.register_callback(T, getattr(E, name), teller(name))


def show(title, places=True):
    """What was told; code that ran already when its events were set is not at the same offsets everywhere."""
    print("--", title)
    for name, code, *rest in log:
        print("  ", name, code, *(rest if places or name == "LINE" else rest[1:]))
    log.clear()


def every(*names):
    n = 0
    for name in names or LOCAL:
        n |= getattr(E, name)
    return n


# one expression, and functions that it calls
def helper(x):
    y = abs(x)
    return y + 1


c = compile("helper(-3) + len('ab')", "<expr>", "eval")
m.set_local_events(T, c, E.CALL)
print(eval(c), m.get_local_events(T, c) == E.CALL, m.get_local_events(T, helper.__code__))
helper(4)
show("expression")
m.set_local_events(T, c, 0)
print(eval(c))
show("no more")


# a function called by others, all events
def watched(n):
    t = 0
    for i in range(n):
        if i % 2:
            t += helper(i)
    return t


def caller(k):
    return [watched(k) for _ in range(2)]


m.set_local_events(T, watched.__code__, every())
print(caller(3), helper(1))
show("function")
m.set_local_events(T, watched.__code__, E.LINE)
print(caller(2))
show("lines")
m.set_local_events(T, watched.__code__, 0)


# events set while the function runs: by itself, by one it calls, further down, by one that fails, by a generator
def switch(code, events):
    m.set_local_events(T, code, events)


def deeper(code, events, n):
    if n:
        return deeper(code, events, n - 1)
    switch(code, events)


def fails(code, events):
    switch(code, events)
    raise KeyError(1)


def gives(code, events):
    yield 1
    switch(code, events)
    yield 2
    yield 3


SOME = every("PY_START", "PY_RESUME", "PY_RETURN", "PY_YIELD", "CALL", "LINE")


def itself():
    a = 1
    m.set_local_events(T, itself.__code__, SOME)
    b = 2
    return a + b


def by_other():
    a = 1
    switch(by_other.__code__, SOME)
    b = helper(a)
    return a + b


def by_deeper():
    a = helper(0) + (deeper(by_deeper.__code__, SOME, 5) or 0) + helper(1)
    b = helper(a)
    return a + b


def by_failure():
    try:
        fails(by_failure.__code__, SOME)
    except KeyError:
        a = 1
    return helper(a)


def by_generator():
    t = 0
    for x in gives(by_generator.__code__, SOME):
        t += x
    return t


for f in itself, by_other, by_deeper, by_failure, by_generator:
    print(f.__name__, f())
    switch(f.__code__, 0)
    helper(1)
    show(f.__name__, False)
    print(f.__name__, f())
    log.clear()
    m.set_local_events(T, f.__code__, 0)


# they end while the function runs
def stops():
    a = helper(1)
    switch(stops.__code__, 0)
    b = helper(2)
    return a + b


switch(stops.__code__, every())
print(stops())
show("stops")


# generators and coroutines
def numbers(n):
    for i in range(n):
        got = yield i
        if got:
            helper(got)
    return "end"


def plain(n):
    yield from range(n)


def takes(g):
    return list(g)


switch(numbers.__code__, every())
print(takes(numbers(2)))
show("generator")
g = numbers(3)
print(next(g), g.send(5), next(g))
g.close()
show("send and close")
switch(numbers.__code__, 0)
g = numbers(2)
print(next(g))
switch(numbers.__code__, every("PY_START", "PY_RETURN", "PY_YIELD", "CALL"))
print(next(g), next(g, "over"))
show("begun before", False)
switch(numbers.__code__, 0)


def delegates():
    r = yield from numbers(2)
    yield r


switch(delegates.__code__, every())
print(takes(delegates()))
show("yield from")
switch(numbers.__code__, every())
print(takes(delegates()))
show("yield from, both")
switch(delegates.__code__, 0)
switch(numbers.__code__, 0)


async def waits(n):
    await sleep(n)
    return n


class sleep:
    def __init__(self, n):
        self.n = n

    def __await__(self):
        for i in range(self.n):
            yield i


switch(waits.__code__, every())
co = waits(2)
try:
    while True:
        print("sent", co.send(None))
except StopIteration as e:
    print("got", e.value)
show("coroutine")
switch(waits.__code__, 0)

# a tool that has had enough of a place
calls = []


def once(code, offset, callee, arg):
    calls.append(callee.__name__)
    return m.DISABLE


m.register_callback(T, E.CALL, once)
c = compile("[abs(1), len('a'), abs(2)]", "<expr>", "eval")
switch(c, E.CALL)
for i in range(3):
    eval(c)
print(calls)
m.restart_events()
eval(c)
eval(c)
print(calls)
m.register_callback(T, E.CALL, teller("CALL"))

# events of all code together with those of one
switch(helper.__code__, E.LINE)
m.set_events(T, E.PY_RETURN)
print(caller(2))
m.set_events(T, 0)
show("both kinds")
print(caller(2))
show("local ones left")
switch(watched.__code__, E.PY_START)
print(caller(2))
show("two functions")
switch(watched.__code__, 0)


# another tool
m.use_tool_id(1, "other")
m.register_callback(1, E.LINE, lambda code, line: log.append(("other", code.co_name, line - code.co_firstlineno)))
m.set_local_events(1, helper.__code__, E.LINE)
helper(2)
show("two tools")
m.set_local_events(1, helper.__code__, 0)
m.free_tool_id(1)
helper(2)
show("one tool")


# a trace function too
def tracer(frame, event, arg):
    if frame.f_code.co_name in ("helper", "watched"):
        log.append(("trace", frame.f_code.co_name, event, frame.f_lineno - frame.f_code.co_firstlineno))
        return tracer


sys.settrace(tracer)
helper(3)
watched(1)
sys.settrace(None)
show("trace function")
helper(3)
show("without it")


# the callback runs watched code: nothing is told of that; and it may fail
def nested(code, line):
    helper(1)
    log.append(("nested", line - code.co_firstlineno))


m.register_callback(T, E.LINE, nested)
helper(2)
show("nested")


def refuses(code, line):
    raise ValueError(line - code.co_firstlineno)


m.register_callback(T, E.LINE, refuses)
for f in helper, watched:
    try:
        f(2)
    except ValueError as e:
        print("refused at", e)
m.register_callback(T, E.LINE, teller("LINE"))
helper(1)
show("after a refusal")
switch(helper.__code__, 0)

# threads
ready, go = threading.Event(), threading.Event()


def works(n):
    a = n
    ready.set()
    go.wait()
    b = helper(a)
    return a + b


def runs():
    out.append(works(1))
    out.append(helper(1))


out = []
t = threading.Thread(target=runs)
t.start()
ready.wait()
switch(works.__code__, every("LINE", "PY_START", "PY_RETURN"))
helper(5)
go.set()
t.join()
print(out)
show("another thread")
ts = [threading.Thread(target=runs) for _ in range(3)]
for t in ts:
    t.start()
for t in ts:
    t.join()
print(len(out), sorted(log) == sorted(log[:len(log) // 3] * 3), len(log))
log.clear()
switch(works.__code__, 0)


# the frame and its variables, seen by the callback
def looks(code, offset, callee, arg):
    f = sys._getframe(1)
    log.append((code.co_name, callee.__name__, f.f_code is code, sorted(f.f_locals), "abs" in f.f_builtins, f.f_lasti == offset))


m.register_callback(T, E.CALL, looks)
c = compile("(lambda v: abs(v) + helper(v))(x)", "<expr>", "eval")
switch(c, E.CALL)
for k in c.co_consts:
    if hasattr(k, "co_code"):
        switch(k, E.CALL)
print(eval(c, {"helper": helper}, {"x": 2}))
for name, *rest in log:
    print("  ", name, *rest)
log.clear()
m.register_callback(T, E.CALL, teller("CALL"))


# a class body
src = "class C:\n    a = abs(-1)\n    def f(self):\n        return self.a\nr = C().f()\n"
c = compile(src, "<class>", "exec")
body = next(k for k in c.co_consts if hasattr(k, "co_code"))
switch(body, every())
ns = {}
exec(c, ns)
print(ns["r"])
show("class body")

# the events go with the code
refs = []
for i in range(50):
    c = compile(f"abs({i}) + helper({i})", "<expr>", "eval")
    switch(c, E.CALL)
    eval(c)
    refs.append(weakref.ref(c))
del c
gc.collect()
print(len(log), sum(r() is not None for r in refs))
log.clear()


def recurses(n):
    return recurses(n + 1)


switch(recurses.__code__, E.PY_START)
try:
    recurses(0)
except RecursionError as e:
    print("deep", len(log) > 100)
log.clear()
helper(1)
print(log)
switch(recurses.__code__, 0)
m.free_tool_id(T)
