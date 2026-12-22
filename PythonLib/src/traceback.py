"""Formatting of tracebacks."""
import linecache
import sys
from _tools import format_exception as _fmt, headline as _headline


class FrameSummary:
    def __init__(self, filename, lineno, name, *, lookup_line=True, locals=None, line=None, **kw):
        self.filename, self.lineno, self.name, self._line, self.locals = filename, lineno, name, line, locals

    @property
    def line(self):
        if self._line is None:
            self._line = linecache.getline(self.filename, self.lineno)
        return self._line.strip()

    def _t(self):
        return (self.filename, self.lineno, self.name, self.line)

    def __iter__(self):
        return iter(self._t())

    def __getitem__(self, i):
        return self._t()[i]

    def __len__(self):
        return 4

    def __eq__(self, o):
        return self._t() == (o._t() if isinstance(o, FrameSummary) else o)

    def __repr__(self):
        return f"<FrameSummary file {self.filename}, line {self.lineno} in {self.name}>"


class StackSummary(list):
    @classmethod
    def extract(cls, frame_gen, *, limit=None, **kw):
        return cls(_limit([FrameSummary(f.f_code.co_filename, n, f.f_code.co_name) for f, n in frame_gen], limit))

    @classmethod
    def from_list(cls, a):
        return cls(x if isinstance(x, FrameSummary) else FrameSummary(*x[:3], line=x[3]) for x in a)

    def format_frame_summary(self, f):
        return f'  File "{f.filename}", line {f.lineno}, in {f.name}\n' + (f"    {f.line}\n" if f.line else "")

    def format(self, **kw):
        out, prev, n = [], None, 0

        def more():
            if n > 3:
                out.append(f"  [Previous line repeated {n - 3} more time{'s' if n > 4 else ''}]\n")
        for f in self:
            k = (f.filename, f.lineno, f.name)
            if k != prev:
                more()
                prev, n = k, 0
            n += 1
            if n <= 3:
                out.append(self.format_frame_summary(f))
        more()
        return out


def _limit(xs, limit):
    if limit is None:
        limit = getattr(sys, "tracebacklimit", None)
    return xs if limit is None else xs[:limit] if limit >= 0 else xs[limit:]


def walk_tb(tb):
    while tb is not None:
        yield tb.tb_frame, tb.tb_lineno
        tb = tb.tb_next


def walk_stack(f):
    f = sys._getframe(2) if f is None else f
    while f is not None:
        yield f, f.f_lineno
        f = f.f_back


def _exc(exc, value):
    return exc if value is None or value is _none else value


_none = object()


def format_exception(exc, /, value=_none, tb=_none, limit=None, chain=True, **kw):
    e = _exc(exc, value)
    if e is None:
        return ["NoneType: None\n"]
    if limit is None and chain and (tb is _none or tb is e.__traceback__):
        return _fmt(e).splitlines(keepends=True)
    return list(TracebackException(type(e), e, e.__traceback__ if tb is _none else tb, limit=limit).format(chain=chain))


def format_exception_only(exc, /, value=_none, **kw):
    e = _exc(exc, value)
    if e is None:
        return ["NoneType: None\n"]
    if isinstance(e, SyntaxError) and e.lineno is not None:
        old, e.__traceback__ = e.__traceback__, None
        c, x, e.__cause__, e.__context__ = e.__cause__, e.__context__, None, None
        try:
            return _fmt(e).splitlines(keepends=True)
        finally:
            e.__traceback__, e.__cause__, e.__context__ = old, c, x
    notes = getattr(e, "__notes__", None) or ()
    head = _headline(e)
    for x in reversed(notes):
        head = head.removesuffix("\n" + str(x))
    return [head + "\n"] + [y + "\n" for x in notes for y in str(x).split("\n")]


def format_exc(limit=None, chain=True):
    return "".join(format_exception(sys.exception(), limit=limit, chain=chain))


def print_exception(exc, /, value=_none, tb=_none, limit=None, file=None, chain=True, **kw):
    (file or sys.stderr).write("".join(format_exception(exc, value, tb, limit, chain)))


def print_exc(limit=None, file=None, chain=True):
    print_exception(sys.exception(), limit=limit, file=file, chain=chain)


def extract_tb(tb, limit=None):
    return StackSummary.extract(walk_tb(tb), limit=limit)


def extract_stack(f=None, limit=None):
    r = StackSummary.extract(walk_stack(sys._getframe(1) if f is None else f))[::-1]
    return StackSummary(r if limit is None else r[-limit:] if limit >= 0 else r[:-limit])


def format_list(l):
    return StackSummary.from_list(l).format()


def format_tb(tb, limit=None):
    return extract_tb(tb, limit).format()


def print_tb(tb, limit=None, file=None):
    (file or sys.stderr).write("".join(format_tb(tb, limit)))


def format_stack(f=None, limit=None):
    return extract_stack(sys._getframe(1) if f is None else f, limit).format()


def print_stack(f=None, limit=None, file=None):
    (file or sys.stderr).write("".join(format_stack(sys._getframe(1) if f is None else f, limit)))


class TracebackException:
    def __init__(self, exc_type, exc_value, exc_traceback, *, limit=None, _seen=None, **kw):
        e, seen = exc_value, _seen or set()
        seen.add(id(e))
        self._only = format_exception_only(e)
        self.exc_type, self._str, self.stack = exc_type, str(e), extract_tb(exc_traceback, limit)
        self.exc_type_str = exc_type.__qualname__
        self.__suppress_context__ = e.__suppress_context__

        def sub(x):
            return None if x is None or id(x) in seen else TracebackException(type(x), x, x.__traceback__, limit=limit, _seen=seen)
        self.__cause__ = sub(e.__cause__)
        self.__context__ = sub(e.__context__)

    @classmethod
    def from_exception(cls, e, **kw):
        return cls(type(e), e, e.__traceback__, **kw)

    def __str__(self):
        return self._str

    def format(self, *, chain=True, **kw):
        if chain and self.__cause__ is not None:
            yield from self.__cause__.format()
            yield "\nThe above exception was the direct cause of the following exception:\n\n"
        elif chain and self.__context__ is not None and not self.__suppress_context__:
            yield from self.__context__.format()
            yield "\nDuring handling of the above exception, another exception occurred:\n\n"
        if self.stack:
            yield "Traceback (most recent call last):\n"
            yield from self.stack.format()
        yield from self._only

    def format_exception_only(self, **kw):
        yield from self._only

    def print(self, *, file=None, chain=True):
        (file or sys.stderr).write("".join(self.format(chain=chain)))
