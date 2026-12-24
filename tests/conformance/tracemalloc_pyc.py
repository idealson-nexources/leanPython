# A module that comes from its .pyc, with its source and without it: tracemalloc gives each block the line that made it
import os
import py_compile
import sys
import tempfile
import tracemalloc

SOURCE = '''
import tracemalloc


def local(n):
    a = b"x" * n
    b = 1
    c = 2
    return a


def attribute(o, n):
    o.v = b"y" * n
    b = 1
    return o.v


def item(d, n):
    d[0] = b"z" * n
    b = 1
    return d[0]


def held(n):
    a = b"w" * n
    b = 1
    s = tracemalloc.take_snapshot()
    return [t.traceback[0].lineno for t in s.traces if t.size > n]


class O:
    pass


def cell(v):
    def f():
        return v, w
    w = 1
    return f.__closure__


def line(v):
    return tracemalloc.get_object_traceback(v)[0].lineno


def file(v):
    return tracemalloc.get_object_traceback(v)[0].filename
'''


def check(m):
    tracemalloc.start()
    try:
        print(m.line(m.local(5000)), m.line(m.attribute(m.O(), 5001)), m.line(m.item({}, 5002)), m.held(50000))
        # the cells of a function are made before it runs: they belong to its caller
        print([m.file(c) == __file__ for c in m.cell(8)])
    finally:
        tracemalloc.stop()


with tempfile.TemporaryDirectory() as d:
    sys.path.insert(0, d)
    for name in "with_source", "without_source":
        path = os.path.join(d, name + ".py")
        with open(path, "w") as f:
            f.write(SOURCE)
        if name == "with_source":
            py_compile.compile(path, doraise=True)
        else:
            py_compile.compile(path, cfile=path + "c", doraise=True)
            os.remove(path)
        print(name)
        check(__import__(name))
