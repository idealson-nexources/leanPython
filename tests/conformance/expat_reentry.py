# Handlers of `pyexpat` that look at the parser or change its data; the timer of `_lsprof`; times that are out of range.
import _lsprof
import io
import pyexpat
import select
import socket
import sys
import threading
import time


def show(name, f):
    try:
        r = f()
    except Exception as e:
        r = f"{type(e).__name__}: {e}"
    print(name, r)


# the data is held while it is read
def held():
    data = bytearray(b"<a>text</a>")
    out = []
    p = pyexpat.ParserCreate()

    def start(name, attrs):
        try:
            data.append(1)
            out.append("grew")
        except BufferError as e:
            out.append(str(e))
    p.StartElementHandler = start
    p.Parse(data, True)
    data.append(1)
    return out, len(data)


show("held", held)


# the text collected is still there while the handler runs
def used():
    out = []
    p = pyexpat.ParserCreate()
    p.buffer_text = True
    p.CharacterDataHandler = lambda s: out.append((s, p.buffer_used, p.buffer_size))
    p.StartElementHandler = lambda name, attrs: out.append((name, p.buffer_used))
    p.EndElementHandler = lambda name: out.append((name, p.buffer_used))
    p.Parse(b"<a>x&amp;y<b/>zz</a>", True)
    return out


show("buffer_used", used)


# what flushes the text calls the handler again, from the handler itself
def again(change):
    out = []
    p = pyexpat.ParserCreate()
    p.buffer_text = True

    def text(s):
        out.append(s)
        if len(out) < 4:
            change(p, len(out), out)
    p.CharacterDataHandler = text
    p.Parse(b"<a>x&amp;y<b/>zz</a>", True)
    return out, p.buffer_size


show("buffer_text", lambda: again(lambda p, n, out: setattr(p, "buffer_text", False)))
show("buffer_size", lambda: again(lambda p, n, out: setattr(p, "buffer_size", 100 + n)))
show("handler", lambda: again(lambda p, n, out: setattr(p, "CharacterDataHandler", lambda s: out.append(("other", s)))))


# a smaller buffer from within the handler
def smaller():
    out = []
    p = pyexpat.ParserCreate()
    p.buffer_size = 6

    def text(s):
        out.append((s, p.buffer_used))
        if len(out) == 1:
            p.buffer_size = 3
    p.CharacterDataHandler = text
    p.Parse(b"<a>abcd&amp;efgh&lt;ij</a>", True)
    return out


show("smaller", smaller)


class Text(str):
    def encode(self, *args):
        print("not called")
        return b"<other/>"


def names(data, final=True):
    out = []
    p = pyexpat.ParserCreate()
    p.StartElementHandler = lambda name, attrs: out.append(name)
    p.Parse(data, final)
    return out


show("str", lambda: names(Text("<a/>")))

data = bytearray(b"<a/>")


class Final:
    def __bool__(self):
        data[1:2] = b"changed"
        return True


show("final first", lambda: names(data, Final()))
show("type", lambda: names(5, True))
show("surrogate", lambda: names("<a>\udc80</a>"))


# nothing is read for a parser that has finished
class File(io.BytesIO):
    def read(self, *args):
        print("read")
        return super().read(*args)


def finished():
    p = pyexpat.ParserCreate()
    p.Parse(b"<a/>", True)
    p.ParseFile(File(b"<b/>"))


def after_error():
    p = pyexpat.ParserCreate()
    try:
        p.Parse(b"<a></b>", True)
    except pyexpat.ExpatError as e:
        print(e)
    p.ParseFile(File(b"<b/>"))


show("finished", finished)
show("after an error", after_error)


# what the timer of the profiler returns
def f():
    pass


errors = []
sys.unraisablehook = lambda u: errors.append(f"{type(u.exc_value).__name__}: {u.exc_value}")


class Five:
    def __index__(self):
        return 5


for value in (1e30, -1e30, float("nan"), float("inf"), 10**10, 10**30, "x", None, 1.5, True, Five()):
    for unit in (0.0, 1.0):
        p = _lsprof.Profiler(lambda: value, unit)
        p.enable(builtins=False)
        f()
        p.disable()
        stats = [e[1:] for e in p.getstats() if getattr(e.code, "co_name", "") == "f"]
        print(type(value).__name__, unit, errors[:1], len(errors), stats)
        errors.clear()

for value in (1e30, float("inf"), -1e30, float("nan"), 10**12, 10**30, "x"):
    s = socket.socket()
    show("settimeout", lambda: s.settimeout(value))
    s.close()
    show("sleep", lambda: time.sleep(value))
    show("acquire", lambda: threading.Lock().acquire(True, value))
    show("select", lambda: select.select([], [], [], value))
