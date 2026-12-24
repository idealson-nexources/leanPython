# What a thread has begun is not begun for the others.
import ctypes
import sys
import threading


def pair(first, second):
    """`second` runs in another thread while `first` waits in the middle: `first` gets the function that lets it run."""
    out = []

    def between():
        t = threading.Thread(target=lambda: out.append(second()))
        t.start()
        t.join()
    r = first(between)
    return r, *out


# `Py_ReprEnter`: 1 for an object whose repr this thread is making
enter, leave = ctypes.pythonapi.Py_ReprEnter, ctypes.pythonapi.Py_ReprLeave
for f in (enter, leave):
    f.argtypes = [ctypes.py_object]
leave.restype = None
o = [1]


def make(between=lambda: None):
    a = enter(o)
    b = enter(o)
    between()
    c = enter(o)
    leave(o)
    d = enter(o)
    leave(o)
    return a, b, c, d


print(pair(make, make))


# a jump asked for by a trace function, after another thread was traced
def steps(out):
    out.append(1)
    out.append(2)
    out.append(3)
    out.append(4)


def traced(jump, opcodes, between=lambda: None):
    first = steps.__code__.co_firstlineno
    out = []

    def tr(frame, event, arg):
        if frame.f_code is not steps.__code__:
            return None
        frame.f_trace_opcodes = opcodes
        if event == "line" and frame.f_lineno == first + 2:
            between()
            if jump:
                try:
                    frame.f_lineno = first + 4
                except Exception as e:
                    out.append(repr(e))
        return tr
    sys.settrace(tr)
    try:
        steps(out)
    finally:
        sys.settrace(None)
    return out


for opcodes in (False, True):
    for other in (False, True):
        print(opcodes, other, pair(lambda b: traced(True, opcodes, b), lambda: traced(other, opcodes)))


# the error of a collation function is for the statement of its own thread
import sqlite3


def sort(fails, runs=150):
    c = sqlite3.connect(":memory:")
    c.execute("create table t(x)")
    c.executemany("insert into t values (?)", [(str(k),) for k in range(40)])
    calls = 0
    wrong = 0

    def order(a, b):
        nonlocal calls
        calls += 1
        if fails and calls % 7 == 3:
            raise ValueError
        return (a > b) - (a < b)
    c.create_collation("own", order)
    for _ in range(runs):
        try:
            rows = c.execute("select x from t order by x collate own").fetchall()
        except (sqlite3.Error, ValueError):
            wrong += not fails
        else:
            wrong += fails or [x for x, in rows] != sorted(str(k) for k in range(40))
    return wrong


sys.setswitchinterval(1e-5)
wrong = []
threads = [threading.Thread(target=lambda fails=fails: wrong.append(sort(fails))) for fails in (True, False)]
for t in threads:
    t.start()
for t in threads:
    t.join()
print(wrong)
