"""Event logging."""
import sys
import os
import time as _time
import traceback as _tb
from string import Template as _Template

CRITICAL = FATAL = 50
ERROR = 40
WARNING = WARN = 30
INFO = 20
DEBUG = 10
NOTSET = 0
_names = {50: "CRITICAL", 40: "ERROR", 30: "WARNING", 20: "INFO", 10: "DEBUG", 0: "NOTSET"}
raiseExceptions = True
logThreads = logProcesses = logMultiprocessing = True


def getLevelName(level):
    if level in _names:
        return _names[level]
    for k, v in _names.items():
        if v == level:
            return k
    return f"Level {level}"


def getLevelNamesMapping():
    return {**{v: k for k, v in _names.items()}, "WARN": 30, "FATAL": 50}


def addLevelName(level, name):
    _names[level] = name


def _check(level):
    if isinstance(level, int):
        return level
    m = getLevelNamesMapping()
    if isinstance(level, str):
        if level not in m:
            raise ValueError(f"Unknown level: {level!r}")
        return m[level]
    raise TypeError(f"Level not an integer or a valid string: {level!r}")


_start = _time.time()


class LogRecord:
    def __init__(self, name, level, pathname, lineno, msg, args, exc_info, func=None, sinfo=None, **kw):
        ct = _time.time()
        self.name, self.msg = name, msg
        if args and len(args) == 1 and isinstance(args[0], dict) and args[0]:
            args = args[0]
        self.args = args
        self.levelname, self.levelno = getLevelName(level), level
        self.pathname = pathname
        self.filename = os.path.basename(pathname)
        self.module = os.path.splitext(self.filename)[0]
        self.exc_info, self.exc_text, self.stack_info = exc_info, None, sinfo
        self.lineno, self.funcName = lineno, func
        self.created = ct
        self.msecs = int((ct - int(ct)) * 1000) + 0.0
        self.relativeCreated = (ct - _start) * 1000
        self.thread, self.threadName, self.processName, self.process, self.taskName = 1, "MainThread", "MainProcess", os.getpid(), None

    def getMessage(self):
        m = str(self.msg)
        return m % self.args if self.args else m

    def __repr__(self):
        return f'<LogRecord: {self.name}, {self.levelno}, {self.pathname}, {self.lineno}, "{self.msg}">'


def makeLogRecord(d):
    r = LogRecord(None, 0, "", 0, "", (), None)
    r.__dict__.update(d)
    return r


class Formatter:
    default_time_format = "%Y-%m-%d %H:%M:%S"
    default_msec_format = "%s,%03d"
    converter = None

    def __init__(self, fmt=None, datefmt=None, style="%", validate=True, *, defaults=None):
        if style not in "%{$":
            raise ValueError("Style must be one of: %,{,$")
        self._style_char = style
        self._fmt = fmt or {"%": "%(message)s", "{": "{message}", "$": "${message}"}[style]
        self.datefmt = datefmt
        self._defaults = defaults or {}

    def formatTime(self, record, datefmt=None):
        ct = (self.converter or _time.localtime)(record.created)
        if datefmt:
            return _time.strftime(datefmt, ct)
        s = _time.strftime(self.default_time_format, ct)
        return self.default_msec_format % (s, record.msecs) if self.default_msec_format else s

    def formatException(self, ei):
        return "".join(_tb.format_exception(ei[1])).rstrip("\n")

    def usesTime(self):
        return "asctime" in self._fmt

    def formatMessage(self, record):
        d = {**self._defaults, **record.__dict__}
        if self._style_char == "%":
            return self._fmt % d
        if self._style_char == "{":
            return self._fmt.format(**d)
        return _Template(self._fmt).substitute(**d)

    def format(self, record):
        record.message = record.getMessage()
        if self.usesTime():
            record.asctime = self.formatTime(record, self.datefmt)
        s = self.formatMessage(record)
        if record.exc_info and not record.exc_text:
            record.exc_text = self.formatException(record.exc_info)
        if record.exc_text:
            s += ("" if s.endswith("\n") else "\n") + record.exc_text
        if record.stack_info:
            s += "\n" + record.stack_info
        return s


_defaultFormatter = Formatter()
BASIC_FORMAT = "%(levelname)s:%(name)s:%(message)s"


class Filter:
    def __init__(self, name=""):
        self.name = name

    def filter(self, record):
        return not self.name or record.name == self.name or record.name.startswith(self.name + ".")


class Filterer:
    def __init__(self):
        self.filters = []

    def addFilter(self, f):
        if f not in self.filters:
            self.filters.append(f)

    def removeFilter(self, f):
        if f in self.filters:
            self.filters.remove(f)

    def filter(self, record):
        for f in self.filters:
            r = f.filter(record) if hasattr(f, "filter") else f(record)
            if not r:
                return False
            if isinstance(r, LogRecord):
                record = r
        return record


class Handler(Filterer):
    def __init__(self, level=NOTSET):
        super().__init__()
        self.level = _check(level)
        self.formatter = None
        self.name = None

    def setLevel(self, level):
        self.level = _check(level)

    def setFormatter(self, fmt):
        self.formatter = fmt

    def format(self, record):
        return (self.formatter or _defaultFormatter).format(record)

    def emit(self, record):
        raise NotImplementedError("emit must be implemented by Handler subclasses")

    def handle(self, record):
        r = self.filter(record)
        if r:
            self.emit(r)
        return r

    def handleError(self, record):
        if raiseExceptions:
            sys.stderr.write("--- Logging error ---\n" + _tb.format_exc())

    def acquire(self):
        pass

    def release(self):
        pass

    def flush(self):
        pass

    def close(self):
        pass

    def __repr__(self):
        return f"<{type(self).__name__} ({getLevelName(self.level)})>"


class StreamHandler(Handler):
    terminator = "\n"

    def __init__(self, stream=None):
        super().__init__()
        self.stream = sys.stderr if stream is None else stream

    def flush(self):
        if hasattr(self.stream, "flush"):
            self.stream.flush()

    def emit(self, record):
        try:
            self.stream.write(self.format(record) + self.terminator)
            self.flush()
        except RecursionError:
            raise
        except Exception:
            self.handleError(record)

    def setStream(self, stream):
        old, self.stream = self.stream, stream
        return old


class _LastResort(StreamHandler):
    stream = property(lambda self: sys.stderr, lambda self, v: None)


class FileHandler(StreamHandler):
    def __init__(self, filename, mode="a", encoding=None, delay=False, errors=None):
        self.baseFilename = os.path.abspath(filename)
        super().__init__(open(filename, mode, encoding=encoding or "utf-8"))

    def close(self):
        self.stream.close()


class NullHandler(Handler):
    def handle(self, record):
        pass

    def emit(self, record):
        pass


lastResort = _LastResort(None)
lastResort.level = WARNING


class Manager:
    def __init__(self):
        self.disable = 0
        self.loggerDict = {}


class Logger(Filterer):
    manager = Manager()

    def __init__(self, name, level=NOTSET):
        super().__init__()
        self.name = name
        self.level = _check(level)
        self.parent = None
        self.propagate = True
        self.handlers = []
        self.disabled = False

    def setLevel(self, level):
        self.level = _check(level)

    def getEffectiveLevel(self):
        l = self
        while l:
            if l.level:
                return l.level
            l = l.parent
        return NOTSET

    def isEnabledFor(self, level):
        return not self.disabled and self.manager.disable < level and level >= self.getEffectiveLevel()

    def debug(self, msg, *args, **kw):
        if self.isEnabledFor(DEBUG):
            self._log(DEBUG, msg, args, **kw)

    def info(self, msg, *args, **kw):
        if self.isEnabledFor(INFO):
            self._log(INFO, msg, args, **kw)

    def warning(self, msg, *args, **kw):
        if self.isEnabledFor(WARNING):
            self._log(WARNING, msg, args, **kw)
    warn = warning

    def error(self, msg, *args, **kw):
        if self.isEnabledFor(ERROR):
            self._log(ERROR, msg, args, **kw)

    def exception(self, msg, *args, exc_info=True, **kw):
        if self.isEnabledFor(ERROR):
            self._log(ERROR, msg, args, exc_info=exc_info, **kw)

    def critical(self, msg, *args, **kw):
        if self.isEnabledFor(CRITICAL):
            self._log(CRITICAL, msg, args, **kw)
    fatal = critical

    def log(self, level, msg, *args, **kw):
        if not isinstance(level, int):
            raise TypeError("level must be an integer")
        if self.isEnabledFor(level):
            self._log(level, msg, args, **kw)

    def makeRecord(self, name, level, fn, lno, msg, args, exc_info, func=None, extra=None, sinfo=None):
        r = LogRecord(name, level, fn, lno, msg, args, exc_info, func, sinfo)
        for k, v in (extra or {}).items():
            if k in ("message", "asctime") or k in r.__dict__:
                raise KeyError(f"Attempt to overwrite {k!r} in LogRecord")
            r.__dict__[k] = v
        return r

    def findCaller(self, stack_info=False, stacklevel=1):
        from _tools import frame
        n = 1
        while (f := frame(n)) is not None and f[0].get("__name__") == "logging":
            n += 1
        if f is None:
            return "(unknown file)", 0, "(unknown function)", None
        for _ in range(stacklevel - 1):
            n += 1
            f = frame(n) or f
        return f[2], f[3], f[1], None

    def _log(self, level, msg, args, exc_info=None, extra=None, stack_info=False, stacklevel=1):
        fn, lno, func, sinfo = self.findCaller(stack_info, stacklevel)
        if exc_info:
            if isinstance(exc_info, BaseException):
                exc_info = (type(exc_info), exc_info, exc_info.__traceback__)
            elif not isinstance(exc_info, tuple):
                exc_info = sys.exc_info()
        self.handle(self.makeRecord(self.name, level, fn, lno, msg, args, exc_info, func, extra, sinfo))

    def handle(self, record):
        if self.disabled:
            return
        r = self.filter(record)
        if r:
            self.callHandlers(r)

    def addHandler(self, h):
        if h not in self.handlers:
            self.handlers.append(h)

    def removeHandler(self, h):
        if h in self.handlers:
            self.handlers.remove(h)

    def hasHandlers(self):
        l = self
        while l:
            if l.handlers:
                return True
            l = l.parent if l.propagate else None
        return False

    def callHandlers(self, record):
        found = 0
        l = self
        while l:
            for h in l.handlers:
                found += 1
                if record.levelno >= h.level:
                    h.handle(record)
            l = l.parent if l.propagate else None
        if not found and lastResort and record.levelno >= lastResort.level:
            lastResort.handle(record)

    def getChild(self, suffix):
        return getLogger(suffix if self is root else f"{self.name}.{suffix}")

    def getChildren(self):
        return {l for l in self.manager.loggerDict.values() if l.parent is self}

    def __repr__(self):
        return f"<{type(self).__name__} {self.name} ({getLevelName(self.getEffectiveLevel())})>"


class RootLogger(Logger):
    def __init__(self, level):
        super().__init__("root", level)


root = RootLogger(WARNING)
Logger.root = root
Manager.root = root
_loggerClass = Logger


def setLoggerClass(c):
    global _loggerClass
    _loggerClass = c


def getLoggerClass():
    return _loggerClass


def getLogger(name=None):
    if not name or name == "root":
        return root
    d = Logger.manager.loggerDict
    l = d.get(name)
    if l is None:
        l = d[name] = _loggerClass(name)
        p = name
        while "." in p:
            p = p.rpartition(".")[0]
            if p in d:
                l.parent = d[p]
                break
        else:
            l.parent = root
        for n, c in d.items():
            if n.startswith(name + ".") and len(c.parent.name) < len(name) or n.startswith(name + ".") and c.parent is root:
                c.parent = l
    return l


class LoggerAdapter:
    def __init__(self, logger, extra=None, merge_extra=False):
        self.logger, self.extra = logger, extra

    def process(self, msg, kw):
        kw["extra"] = self.extra
        return msg, kw

    def log(self, level, msg, *a, **k):
        if self.logger.isEnabledFor(level):
            msg, k = self.process(msg, k)
            self.logger.log(level, msg, *a, **k)

    def debug(self, msg, *a, **k):
        self.log(DEBUG, msg, *a, **k)

    def info(self, msg, *a, **k):
        self.log(INFO, msg, *a, **k)

    def warning(self, msg, *a, **k):
        self.log(WARNING, msg, *a, **k)

    def error(self, msg, *a, **k):
        self.log(ERROR, msg, *a, **k)

    def exception(self, msg, *a, exc_info=True, **k):
        self.log(ERROR, msg, *a, exc_info=exc_info, **k)

    def critical(self, msg, *a, **k):
        self.log(CRITICAL, msg, *a, **k)

    def __getattr__(self, n):
        return getattr(self.logger, n)


def basicConfig(**kw):
    if kw.pop("force", False):
        for h in root.handlers[:]:
            root.removeHandler(h)
            h.close()
    if not root.handlers:
        hs = kw.get("handlers")
        if hs is None:
            fn = kw.get("filename")
            hs = [FileHandler(fn, kw.get("filemode", "a")) if fn else StreamHandler(kw.get("stream"))]
        style = kw.get("style", "%")
        fmt = Formatter(kw.get("format") or {"%": BASIC_FORMAT, "{": "{levelname}:{name}:{message}", "$": "${levelname}:${name}:${message}"}[style],
                        kw.get("datefmt"), style)
        for h in hs:
            if h.formatter is None:
                h.setFormatter(fmt)
            root.addHandler(h)
        if kw.get("level") is not None:
            root.setLevel(kw["level"])


def debug(msg, *a, **k):
    root.handlers or basicConfig()
    root.debug(msg, *a, **k)


def info(msg, *a, **k):
    root.handlers or basicConfig()
    root.info(msg, *a, **k)


def warning(msg, *a, **k):
    root.handlers or basicConfig()
    root.warning(msg, *a, **k)


def error(msg, *a, **k):
    root.handlers or basicConfig()
    root.error(msg, *a, **k)


def exception(msg, *a, exc_info=True, **k):
    error(msg, *a, exc_info=exc_info, **k)


def critical(msg, *a, **k):
    root.handlers or basicConfig()
    root.critical(msg, *a, **k)


fatal = critical


def log(level, msg, *a, **k):
    root.handlers or basicConfig()
    root.log(level, msg, *a, **k)


def disable(level=CRITICAL):
    root.manager.disable = _check(level)


def shutdown():
    pass


def captureWarnings(capture):
    pass
