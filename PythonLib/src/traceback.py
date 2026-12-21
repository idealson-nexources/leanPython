"""Formatting of tracebacks."""
import sys
from _tools import format_exception as _fmt, headline as _headline


class FrameSummary:
    def __init__(self, filename, lineno, name, line=""):
        self.filename, self.lineno, self.name, self.line = filename, lineno, name, line

    def __iter__(self):
        return iter((self.filename, self.lineno, self.name, self.line))

    def __getitem__(self, i):
        return (self.filename, self.lineno, self.name, self.line)[i]


class StackSummary(list):
    def format(self):
        return format_list(self)


def _exc(exc, value):
    return value if value is not None else exc


_none = object()


def format_exception(exc, /, value=None, tb=None, limit=None, chain=True, **kw):
    e = _exc(exc, value)
    if e is None:
        return ["NoneType: None\n"]
    return _fmt(e).splitlines(keepends=True)


def format_exception_only(exc, /, value=None, **kw):
    e = _exc(exc, value)
    if e is None:
        return ["NoneType: None\n"]
    return [_headline(e) + "\n"] + [str(n) + "\n" for n in getattr(e, "__notes__", ())]


def format_exc(limit=None, chain=True):
    return "".join(format_exception(sys.exception()))


def print_exception(exc, /, value=None, tb=None, limit=None, file=None, chain=True, **kw):
    (file or sys.stderr).write("".join(format_exception(exc, value, tb)))


def print_exc(limit=None, file=None, chain=True):
    print_exception(sys.exception(), file=file)


def extract_tb(tb, limit=None):
    return StackSummary(FrameSummary(*f) for f in getattr(tb, "frames", ()))


def extract_stack(f=None, limit=None):
    from _tools import frame
    out = []
    n = 1
    while (x := frame(n)) is not None:
        out.append(FrameSummary(x[2], x[3], x[1]))
        n += 1
    return StackSummary(out[::-1])


def format_list(l):
    return [f'  File "{f[0]}", line {f[1]}, in {f[2]}\n' + (f"    {f[3]}\n" if f[3] else "") for f in l]


def format_tb(tb, limit=None):
    return format_list(extract_tb(tb))


def print_tb(tb, limit=None, file=None):
    (file or sys.stderr).write("".join(format_tb(tb)))


def format_stack(f=None, limit=None):
    return format_list(extract_stack())


def print_stack(f=None, limit=None, file=None):
    (file or sys.stderr).write("".join(format_stack()))


class TracebackException:
    def __init__(self, t, v, tb, **kw):
        self._e = v
        self.stack = extract_tb(tb)

    @classmethod
    def from_exception(cls, e, **kw):
        return cls(type(e), e, e.__traceback__)

    def format(self, **kw):
        yield from format_exception(self._e)

    def format_exception_only(self, **kw):
        yield from format_exception_only(self._e)
