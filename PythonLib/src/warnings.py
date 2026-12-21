"""Warning control."""
import sys

filters = []
_seen = set()


class WarningMessage:
    def __init__(self, message, category, filename, lineno, file=None, line=None, source=None):
        self.message, self.category, self.filename, self.lineno = message, category, filename, lineno


def formatwarning(message, category, filename, lineno, line=None):
    return f"{filename}:{lineno}: {category.__name__}: {message}\n"


def showwarning(message, category, filename, lineno, file=None, line=None):
    (file or sys.stderr).write(formatwarning(message, category, filename, lineno))


_record = None


def _action(text, category, module):
    import re
    for act, msg, cat, mod in filters:
        if (not msg or re.match(msg, text, re.I)) and issubclass(category, cat) and (not mod or re.match(mod, module)):
            return act
    if issubclass(category, (DeprecationWarning, PendingDeprecationWarning, ImportWarning, ResourceWarning)):
        return "default" if module == "__main__" and category is DeprecationWarning else "ignore"
    return "default"


def warn(message, category=None, stacklevel=1, source=None, *, skip_file_prefixes=()):
    from _tools import frame
    if isinstance(message, Warning):
        category = type(message)
    else:
        category = category or UserWarning
        if not (isinstance(category, type) and issubclass(category, Warning)):
            raise TypeError(f"category must be a Warning subclass, not '{type(category).__name__}'")
        message = category(message)
    f = frame(stacklevel) or ({}, "?", "sys", 1, {})
    module = f[0].get("__name__", "?")
    act = _action(str(message), category, module)
    if act == "error":
        raise message
    if act == "ignore":
        return
    key = (str(message), category, module, f[3] if act == "default" else 0)
    if act in ("default", "module", "once"):
        if key in _seen and _record is None:
            return
        _seen.add(key)
    if _record is not None:
        _record.append(WarningMessage(message, category, f[2], f[3]))
    else:
        showwarning(message, category, f[2], f[3])


def warn_explicit(message, category, filename, lineno, **kw):
    showwarning(message, category, filename, lineno)


def filterwarnings(action, message="", category=Warning, module="", lineno=0, append=False):
    f = (action, message, category, module)
    filters.append(f) if append else filters.insert(0, f)


def simplefilter(action, category=Warning, lineno=0, append=False):
    filterwarnings(action, "", category, "", 0, append)


def resetwarnings():
    filters.clear()


class catch_warnings:
    def __init__(self, *, record=False, module=None, action=None, category=Warning, lineno=0, append=False):
        self._rec = record
        self._action = (action, category) if action else None

    def __enter__(self):
        global _record
        self._old = (_record, filters[:])
        if self._rec:
            _record = []
        if self._action:
            simplefilter(*self._action)
        return _record if self._rec else None

    def __exit__(self, *exc):
        global _record
        _record = self._old[0]
        filters[:] = self._old[1]


class deprecated:
    def __init__(self, message, /, *, category=DeprecationWarning, stacklevel=1):
        self.message, self.category, self.stacklevel = message, category, stacklevel

    def __call__(self, f):
        import functools
        if isinstance(f, type):
            f.__deprecated__ = self.message
            return f

        @functools.wraps(f)
        def w(*a, **k):
            warn(self.message, self.category, self.stacklevel + 1)
            return f(*a, **k)
        w.__deprecated__ = self.message
        return w
