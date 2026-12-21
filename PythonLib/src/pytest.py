"""A compact pytest: fixtures, parametrisation, marks and async tests. Run with `leanPython -m pytest`."""
import asyncio as _aio
import contextlib as _ctx
import inspect as _in
import os as _os
import re as _re
import sys as _sys
import time as _time
import traceback as _tb
import types as _types

__version__ = "8.3.3"


class OutcomeException(BaseException): pass


class _Skipped(OutcomeException): pass


class _Failed(OutcomeException): pass


class _XFailed(_Failed): pass


class UsageError(Exception): pass
class PytestWarning(UserWarning): pass


def fail(reason="", pytrace=True): raise _Failed(reason)
def skip(reason="", *, allow_module_level=False): raise _Skipped(reason)
def xfail(reason=""): raise _XFailed(reason)
def exit(reason="", returncode=None): raise SystemExit(returncode if returncode is not None else reason)


fail.Exception, skip.Exception, xfail.Exception = _Failed, _Skipped, _XFailed


def importorskip(name, minversion=None, reason=None):
    try:
        return __import__(name)
    except ImportError as e:
        raise _Skipped(reason or f"could not import {name!r}: {e}") from None


# ---------------------------------------------------------------- raises, approx
class ExceptionInfo:
    value = None

    @property
    def type(self):
        return type(self.value)

    @property
    def tb(self):
        return self.value.__traceback__

    def match(self, pattern):
        s = str(self.value)
        if not _re.search(pattern, s):
            raise AssertionError(f"Regex pattern did not match.\n Regex: {pattern!r}\n Input: {s!r}")
        return True

    def exconly(self):
        return f"{self.type.__name__}: {self.value}"


class _Raises:
    def __init__(self, exc, match=None):
        self.exc, self.pattern = exc, match
        self.info = ExceptionInfo()

    def __enter__(self):
        return self.info

    def __exit__(self, t, v, tb):
        if t is None:
            fail(f"DID NOT RAISE {self.exc!r}")
        if not issubclass(t, self.exc):
            return False
        self.info.value = v
        if self.pattern is not None:
            self.info.match(self.pattern)
        return True


def raises(expected_exception, *args, match=None, **kw):
    r = _Raises(expected_exception, match)
    if not args:
        return r
    with r as info:
        args[0](*args[1:], **kw)
    return info


@_ctx.contextmanager
def warns(expected=Warning, *, match=None):
    import warnings
    with warnings.catch_warnings(record=True) as rec:
        warnings.simplefilter("always")
        yield rec
    if not any(issubclass(w.category, expected) and (match is None or _re.search(match, str(w.message))) for w in rec):
        fail(f"DID NOT WARN. No warnings of type {expected} were emitted.")


class approx:
    __hash__ = None

    def __init__(self, expected, rel=None, abs=None, nan_ok=False):
        self.expected, self.rel, self.abs, self.nan_ok = expected, rel, abs, nan_ok

    def _tol(self, x):
        a = 1e-12 if self.abs is None else self.abs
        return a if self.rel is None and self.abs is not None else max(a, (1e-6 if self.rel is None else self.rel) * abs(x))

    def _eq(self, a, e):
        if isinstance(e, dict):
            return isinstance(a, dict) and a.keys() == e.keys() and all(self._eq(a[k], e[k]) for k in e)
        if isinstance(e, (list, tuple)):
            return len(a) == len(e) and all(self._eq(x, y) for x, y in zip(a, e))
        if a == e:
            return True
        if not isinstance(e, (int, float)):
            return False
        if a != a or e != e:
            return self.nan_ok and a != a and e != e
        return abs(e) != float("inf") and abs(a - e) <= self._tol(e)

    def __eq__(self, actual):
        return self._eq(actual, self.expected)

    def __repr__(self):
        e = self.expected
        return f"{e} ± {self._tol(e):.1e}" if isinstance(e, (int, float)) else f"approx({e!r})"


# ---------------------------------------------------------------- marks
class Mark:
    def __init__(self, name, args, kwargs):
        self.name, self.args, self.kwargs = name, args, kwargs


class MarkDecorator:
    def __init__(self, name, args=(), kwargs=None):
        self.mark = Mark(name, args, kwargs or {})
        self.name, self.args, self.kwargs = name, args, self.mark.kwargs

    def __call__(self, *a, **k):
        if len(a) == 1 and not k and (isinstance(a[0], (type, _types.FunctionType))):
            f = a[0]
            own = f.__dict__.get("pytestmark", [])
            f.pytestmark = (list(own) if isinstance(own, (list, tuple)) else [own]) + [self]
            return f
        return MarkDecorator(self.name, self.args + a, {**self.kwargs, **k})


class _MarkGen:
    def __getattr__(self, name):
        if name.startswith("__"):
            raise AttributeError(name)
        return MarkDecorator(name)


mark = _MarkGen()


class ParameterSet:
    def __init__(self, values, marks, id):
        self.values, self.marks, self.id = values, marks, id


def param(*values, marks=(), id=None):
    return ParameterSet(values, list(marks) if isinstance(marks, (list, tuple)) else [marks], id)


# ---------------------------------------------------------------- fixtures
class _Fixture:
    def __init__(self, func, scope, params, autouse, ids, name):
        self.func, self.scope, self.params, self.autouse, self.ids, self.name = func, scope, params, autouse, ids, name
        self.__name__, self.__doc__ = func.__name__, func.__doc__

    def __call__(self, *a, **k):
        fail(f'Fixture "{self.__name__}" called directly. Fixtures are not meant to be called directly')


def fixture(fixture_function=None, *, scope="function", params=None, autouse=False, ids=None, name=None):
    dec = lambda f: _Fixture(f, scope, list(params) if params is not None else None, autouse, ids, name or f.__name__)
    return dec(fixture_function) if fixture_function is not None else dec


yield_fixture = fixture


class MonkeyPatch:
    def __init__(self):
        self._undo = []

    @classmethod
    @_ctx.contextmanager
    def context(cls):
        m = cls()
        try:
            yield m
        finally:
            m.undo()

    def setattr(self, target, name, value=..., raising=True):
        if value is ...:
            path, value = target, name
            mod, _, name = path.rpartition(".")
            target = _resolve(mod)
        old = target.__dict__.get(name, ...) if isinstance(target, type) else getattr(target, name, ...)
        if old is ... and raising and not hasattr(target, name):
            raise AttributeError(f"{target!r} has no attribute {name!r}")
        self._undo.append((lambda: setattr(target, name, old)) if old is not ... else lambda: delattr(target, name))
        setattr(target, name, value)

    def delattr(self, target, name, raising=True):
        if not hasattr(target, name):
            if raising:
                raise AttributeError(name)
            return
        old = getattr(target, name)
        self._undo.append(lambda: setattr(target, name, old))
        delattr(target, name)

    def setitem(self, d, k, v):
        old = d.get(k, ...)
        self._undo.append((lambda: d.__setitem__(k, old)) if old is not ... else lambda: d.pop(k, None))
        d[k] = v

    def delitem(self, d, k, raising=True):
        if k not in d:
            if raising:
                raise KeyError(k)
            return
        old = d[k]
        self._undo.append(lambda: d.__setitem__(k, old))
        del d[k]

    def setenv(self, name, value, prepend=None):
        if prepend and name in _os.environ:
            value = str(value) + prepend + _os.environ[name]
        self.setitem(_os.environ, name, str(value))

    def delenv(self, name, raising=True):
        self.delitem(_os.environ, name, raising)

    def syspath_prepend(self, p):
        old = _sys.path[:]
        self._undo.append(lambda: _sys.path.__setitem__(slice(None), old))
        _sys.path.insert(0, str(p))

    def chdir(self, p):
        old = _os.getcwd()
        self._undo.append(lambda: _os.chdir(old))
        _os.chdir(p)

    def undo(self):
        while self._undo:
            self._undo.pop()()


def _resolve(path):
    parts = path.split(".")
    for i in range(len(parts), 0, -1):
        n = ".".join(parts[:i])
        try:
            __import__(n)
        except ModuleNotFoundError:
            continue
        o = _sys.modules[n]
        for p in parts[i:]:
            o = getattr(o, p)
        return o
    raise ImportError(f"No module named {path!r}")


class CaptureFixture:
    def __init__(self):
        import io
        self._io = io
        self._old = _sys.stdout, _sys.stderr
        self._new()

    def _new(self):
        self._o, self._e = self._io.StringIO(), self._io.StringIO()
        _sys.stdout, _sys.stderr = self._o, self._e

    def readouterr(self):
        import collections
        r = collections.namedtuple("CaptureResult", "out err")(self._o.getvalue(), self._e.getvalue())
        self._new()
        return r

    def close(self):
        _sys.stdout, _sys.stderr = self._old


class LogCaptureFixture:
    def __init__(self):
        import logging
        self._l = logging
        outer = self

        class H(logging.Handler):
            def emit(self, r):
                outer.records.append(r)
                outer._text.append(outer._fmt.format(r))
        self._fmt = logging.Formatter("%(levelname)-8s %(name)s:%(filename)s:%(lineno)d %(message)s")
        self.records, self._text, self.handler, self._saved = [], [], H(), []
        logging.getLogger().addHandler(self.handler)

    @property
    def text(self):
        return "".join(t + "\n" for t in self._text)

    @property
    def messages(self):
        return [r.getMessage() for r in self.records]

    @property
    def record_tuples(self):
        return [(r.name, r.levelno, r.getMessage()) for r in self.records]

    def clear(self):
        self.records.clear()
        self._text.clear()

    def set_level(self, level, logger=None):
        l = self._l.getLogger(logger)
        self._saved.append((l, l.level))
        l.setLevel(level)

    @_ctx.contextmanager
    def at_level(self, level, logger=None):
        l = self._l.getLogger(logger)
        old = l.level
        l.setLevel(level)
        try:
            yield
        finally:
            l.setLevel(old)

    def close(self):
        self._l.getLogger().removeHandler(self.handler)
        for l, v in reversed(self._saved):
            l.setLevel(v)


def _f_monkeypatch():
    m = MonkeyPatch()
    yield m
    m.undo()


def _f_tmp_path():
    import pathlib
    import shutil
    import tempfile
    d = tempfile.mkdtemp()
    yield pathlib.Path(d)
    shutil.rmtree(d, ignore_errors=True)


class _TmpFactory:
    def mktemp(self, basename, numbered=True):
        import pathlib
        import tempfile
        return pathlib.Path(tempfile.mkdtemp(prefix=basename))


def _f_capsys():
    c = CaptureFixture()
    yield c
    c.close()


def _f_caplog():
    c = LogCaptureFixture()
    yield c
    c.close()


def _f_recwarn():
    import warnings
    with warnings.catch_warnings(record=True) as w:
        warnings.simplefilter("always")
        yield w


_BUILTIN = {n: _Fixture(f, s, None, False, None, n) for n, f, s in (
    ("monkeypatch", _f_monkeypatch, "function"), ("tmp_path", _f_tmp_path, "function"), ("capsys", _f_capsys, "function"),
    ("caplog", _f_caplog, "function"), ("recwarn", _f_recwarn, "function"), ("tmp_path_factory", lambda: _TmpFactory(), "session"),
    ("anyio_backend", lambda: "asyncio", "session"))}


# ---------------------------------------------------------------- collection
class Item:
    def __init__(self, module, cls, name, func, params, marks, id, path):
        self.module, self.cls, self.name, self.func, self.params, self.marks, self.path = module, cls, name + (f"[{id}]" if id else ""), func, params, marks, path
        self.nodeid = "::".join([path] + ([cls.__qualname__.replace(".", "::")] if cls else []) + [self.name])
        self.originalname = name

    def iter_markers(self, name=None):
        return (m.mark for m in self.marks if name is None or m.name == name)

    def get_closest_marker(self, name, default=None):
        return next(self.iter_markers(name), default)


Function = Item


class Config:
    def __init__(self, opts):
        self.option = opts
        self.rootpath = _os.getcwd()

    def getoption(self, name, default=None, skip=False):
        return getattr(self.option, name.lstrip("-").replace("-", "_"), default)

    def addinivalue_line(self, name, line): pass
    def getini(self, name): return []


class FixtureRequest:
    def __init__(self, runner, item, fx=None, param=...):
        self._runner, self.node, self.config, self.fixturename = runner, item, runner.config, fx and fx.name
        self.function, self.cls, self.module = item.func, item.cls, item.module
        self.scope = fx.scope if fx else "function"
        self.instance = runner.instance
        self._fin = []
        if param is not ...:
            self.param = param

    def getfixturevalue(self, name):
        return self._runner.fixture(name, self.node)

    def addfinalizer(self, f):
        self._fin.append(f)


def _marks_of(o):
    m = getattr(o, "__dict__", {}).get("pytestmark", [])
    return list(m) if isinstance(m, (list, tuple)) else [m]


def _idval(v, name, i):
    if isinstance(v, bool) or v is None or isinstance(v, (int, float, complex)):
        return str(v)
    if isinstance(v, str):
        return v.encode("unicode_escape").decode()
    if isinstance(v, bytes):
        return "".join(chr(b) if 32 <= b < 127 else f"\\x{b:02x}" for b in v)
    if isinstance(v, (type, _types.FunctionType)):
        return v.__name__
    return f"{name}{i}"


def _expand(f, marks):
    """[(params, extra marks, id)] for the parametrize marks, innermost decorator varying fastest last."""
    combos = [({}, [], [])]
    for m in marks:
        if m.name != "parametrize":
            continue
        names, vals = m.args[0], list(m.args[1])
        ids = m.kwargs.get("ids")
        if isinstance(names, str):
            names = [n.strip() for n in names.split(",") if n.strip()]
        rows = []
        for i, v in enumerate(vals):
            ex, pid = [], None
            if isinstance(v, ParameterSet):
                ex, pid, v = v.marks, v.id, v.values
            elif len(names) == 1:
                v = (v,)
            if len(v) != len(names):
                raise UsageError(f"{f.__name__}: in \"parametrize\" the number of names ({len(names)}) must be equal to the number of values ({len(v)})")
            if pid is None and ids is not None:
                if callable(ids):
                    pid = "-".join(str(r) if (r := ids(x)) is not None else _idval(x, n, i) for n, x in zip(names, v))
                else:
                    pid = list(ids)[i]
                    pid = None if pid is None else str(pid)
            if pid is None:
                pid = "-".join(_idval(x, n, i) for n, x in zip(names, v))
            rows.append((dict(zip(names, v)), ex, pid))
        indirect = m.kwargs.get("indirect", False)
        if indirect:
            rows = [({(("indirect", k) if indirect is True or k in indirect else k): v for k, v in p.items()}, e, i) for p, e, i in rows]
        ns = [i for _, _, i in rows]
        rows = [(p, e, i if ns.count(i) == 1 else f"{i}{ns[:k].count(i)}") for k, (p, e, i) in enumerate(rows)]
        combos = [({**a, **p}, b + e, c + [i]) for p, e, i in rows for a, b, c in combos]
    return combos


def _unwrap_fn(f):
    while hasattr(f, "__wrapped__") and not hasattr(f, "hypothesis"):
        f = f.__wrapped__
    return f


def _argnames(f, method):
    f = _unwrap_fn(f)
    c = f.__code__
    ns = c.co_varnames[:c.co_argcount]
    ns = ns[:len(ns) - len(f.__defaults__ or ())]
    return ns[1:] if method else ns + c.co_varnames[c.co_argcount:c.co_argcount + c.co_kwonlyargcount]


class _Runner:
    def __init__(self, config):
        self.config = config
        self.instance = None
        self.cache = {}      # (name, scope key, param) -> value
        self.fin = []        # (scope, scope key, finalizer)
        self.loop = None
        self.conftests = {}

    # fixtures: innermost definition wins (class, module, conftests outwards, builtin)
    def find(self, name, item, below=None):
        found = below is None
        for ns in self.layers(item):
            fx = ns.get(name)
            if fx is not None:
                if found:
                    return fx
                if fx is below:
                    found = True
        fail(f"fixture '{name}' not found")

    def layers(self, item):
        for c in item.cls.__mro__ if item.cls else ():
            yield {v.name: v for v in c.__dict__.values() if isinstance(v, _Fixture)}
        yield self.modfix(item.module)
        for m in reversed(self.conftests_for(item.path)):
            yield self.modfix(m)
        yield _BUILTIN

    def modfix(self, m):
        d = m.__dict__.get("__pytest_fixtures__")
        if d is None:
            d = {v.name: v for v in list(m.__dict__.values()) if isinstance(v, _Fixture)}
            m.__pytest_fixtures__ = d
        return d

    def conftests_for(self, path):
        out = []
        d = _os.path.dirname(_os.path.abspath(path))
        root = _os.path.abspath(self.config.rootpath)
        while True:
            m = self.conftests.get(d, ...)
            if m is ...:
                p = _os.path.join(d, "conftest.py")
                m = self.conftests[d] = _load(p) if _os.path.exists(p) else None
            if m is not None:
                out.insert(0, m)
            if d == root or not d.startswith(root):
                return out
            d = _os.path.dirname(d)

    def key(self, scope, item):
        return {"session": None, "package": _os.path.dirname(item.path), "module": item.path, "class": (item.path, item.cls), "function": item.nodeid}[scope]

    def fixture(self, name, item, fx=None):
        if name == "request":
            return FixtureRequest(self, item)
        fx = fx or self.find(name, item)
        param = item.params.get(("indirect", name), item.params.get(("fixture", name), ...))
        k = (id(fx), self.key(fx.scope, item), param if fx.params is None else repr(param))
        if k in self.cache:
            r = self.cache[k]
            if isinstance(r, _Raised):
                raise r.e
            return r
        try:
            req = FixtureRequest(self, item, fx, param)
            f = fx.func
            method = isinstance(f, _types.FunctionType) and "self" == (f.__code__.co_varnames + ("",))[0]
            kw = {}
            for a in _argnames(f, method):
                kw[a] = req if a == "request" else self.fixture(a, item, self.find(name, item, fx) if a == name else None)
            args = (self.instance,) if method else ()
            sk = (fx.scope, self.key(fx.scope, item))
            if _in.isasyncgenfunction(f):
                g = f(*args, **kw)
                v = self.run(g.__anext__())

                def fin():
                    try:
                        self.run(g.__anext__())
                    except StopAsyncIteration:
                        pass
                self.fin.append((sk, fin, k))
            elif _in.iscoroutinefunction(f):
                v = self.run(f(*args, **kw))
            elif _in.isgeneratorfunction(f):
                g = f(*args, **kw)
                v = next(g)
                self.fin.append((sk, lambda: next(g, None), k))
            else:
                v = f(*args, **kw)
            for q in req._fin:
                self.fin.append((sk, q, k))
        except (Exception, OutcomeException) as e:
            self.cache[k] = _Raised(e)
            raise
        self.cache[k] = v
        if not any(x[2] == k for x in self.fin):
            self.fin.append((sk, lambda: None, k))
        return v

    def run(self, coro):
        if self.loop is None:
            self.loop = _aio.new_event_loop()
        return self.loop.run_until_complete(coro)

    def teardown(self, keep):
        errs = []
        rest = []
        for sk, f, k in reversed(self.fin):
            if keep(sk):
                rest.insert(0, (sk, f, k))
                continue
            self.cache.pop(k, None)
            try:
                f()
            except (Exception, OutcomeException) as e:
                errs.append(e)
        self.fin = rest
        for k in [k for k, v in self.cache.items() if isinstance(v, _Raised)]:
            del self.cache[k]
        if errs:
            raise errs[0]

    def autouse(self, item):
        seen = {}
        for ns in self.layers(item):
            for n, fx in ns.items():
                if fx.autouse and n not in seen:
                    seen[n] = fx
        return seen

    def execute(self, item):
        self.instance = item.cls() if item.cls else None
        inst = self.instance
        for n in self.autouse(item):
            self.fixture(n, item)
        for m in item.iter_markers("usefixtures"):
            for n in m.args:
                self.fixture(n, item)
        kw = {}
        for a in _argnames(item.func, item.cls is not None and not item.static):
            if a in item.params:
                kw[a] = item.params[a]
            elif a not in getattr(item.func, "hypothesis", ()):
                kw[a] = self.fixture(a, item)
        f = getattr(inst, item.originalname) if inst is not None else item.func
        if hasattr(inst, "setup_method"):
            inst.setup_method(*(f,) if _in.signature(inst.setup_method).parameters else ())
        try:
            r = f(**kw)
            if _in.iscoroutine(r):
                self.run(r)
        finally:
            if hasattr(inst, "teardown_method"):
                inst.teardown_method(*(f,) if _in.signature(inst.teardown_method).parameters else ())
            if self.loop is not None:
                for t in _aio.all_tasks(self.loop):
                    t.cancel()


class _Raised:
    def __init__(self, e):
        self.e = e


def _load(path):
    """Import a test file under its package-qualified name."""
    path = _os.path.abspath(path)
    d, name = _os.path.split(path)
    parts = [name[:-3]]
    while _os.path.exists(_os.path.join(d, "__init__.py")):
        d, p = _os.path.split(d)
        parts.insert(0, p)
    if d not in _sys.path:
        _sys.path.insert(0, d)
    n = ".".join(parts)
    old = _sys.modules.get(n)
    if old is not None and _os.path.abspath(getattr(old, "__file__", "")) != path:
        del _sys.modules[n]
    __import__(n)
    return _sys.modules[n]


def _collect(path, runner):
    conf = runner.conftests_for(path)
    mod = _load(path)
    items = []

    def funcs(ns, cls, marks):
        for n, v in list(ns.items()):
            static = isinstance(v, staticmethod)
            v = v.__func__ if static else v
            if n.startswith("test") and isinstance(v, _types.FunctionType):
                ms = list(reversed(_marks_of(v))) + marks
                rows = _expand(v, ms)
                names = _argnames(v, cls is not None and not static)
                probe = Item(mod, cls, n, v, {}, ms, "", path)
                todo, seen = [a for a in names if a != "request"] + list(runner.autouse(probe)) + [a for m in ms if m.name == "usefixtures" for a in m.args], set()
                while todo:
                    a = todo.pop(0)
                    if a in seen or any(a in p for p, _, _ in rows) or a in getattr(v, "hypothesis", ()):
                        continue
                    seen.add(a)
                    fx = next((l[a] for l in runner.layers(probe) if a in l), None)
                    if fx is None:
                        continue
                    todo += [x for x in _argnames(fx.func, "self" == (fx.func.__code__.co_varnames + ("",))[0]) if x != "request"]
                    if fx.params is not None and not any(("indirect", a) in p for p, _, _ in rows):
                        ps = [(x.values[0], x.marks, x.id) if isinstance(x, ParameterSet) else (x, [], None) for x in fx.params]
                        ids = fx.ids
                        rows = [({**p, ("fixture", a): x}, e + mk, i + [pid or (ids(x) if callable(ids) else ids[j] if ids else _idval(x, a, j))])
                                for p, e, i in rows for j, (x, mk, pid) in enumerate(ps)]
                for p, ex, i in rows:
                    it = Item(mod, cls, n, v, p, ex + ms, "-".join(i), path)
                    it.static = static
                    items.append(it)
            elif isinstance(v, type) and n.startswith("Test") and "__init__" not in v.__dict__:
                d = {}
                for b in reversed(v.__mro__[:-1]):
                    for k, x in b.__dict__.items():
                        d.pop(k, None)
                        d[k] = x
                funcs(d, v, [m for b in v.__mro__ for m in reversed(_marks_of(b))] + marks)
    funcs({k: v for k, v in mod.__dict__.items() if not isinstance(v, type) or v.__module__ == mod.__name__ or k.startswith("Test")}, None, _marks_of(mod))
    if any(isinstance(v, type) for v in mod.__dict__.values()) and "unittest" in _sys.modules:
        import unittest
        for n, v in list(mod.__dict__.items()):
            if isinstance(v, type) and issubclass(v, unittest.TestCase) and v is not unittest.TestCase and not n.startswith("Test"):
                funcs(v.__dict__, v, [])
    return items


def _find(args, ignore):
    for a in args:
        a, _, node = a.partition("::")
        if _os.path.isfile(a):
            yield a, node
            continue
        for d, ds, fs in _os.walk(a):
            ds[:] = sorted(x for x in ds if not x.startswith((".", "__pycache__")) and not any(_os.path.abspath(_os.path.join(d, x)) == _os.path.abspath(i) for i in ignore))
            for f in sorted(fs):
                if f.endswith(".py") and (f.startswith("test_") or f.endswith("_test.py")):
                    yield _os.path.join(d, f), node


def _keyword(expr, words):
    names = " ".join(words).lower()
    e = _re.sub(r"[^\s()]+", lambda m: m.group() if m.group() in ("and", "or", "not") else str(m.group().lower() in names), expr)
    return eval(e)


def _condition(m, item):
    if not m.args and "condition" not in m.kwargs:
        return True
    return any(eval(c, dict(item.module.__dict__)) if isinstance(c, str) else c for c in m.args or [m.kwargs["condition"]])


def _short(e):
    s = str(e) if not isinstance(e, AssertionError) or e.args else "assert"
    return f"{type(e).__name__}: {s}".split("\n")[0][:200] if not isinstance(e, OutcomeException) else str(e).split("\n")[0]


def main(args=None, plugins=None):
    import argparse
    ap = argparse.ArgumentParser(prog="pytest", add_help=True, allow_abbrev=False)
    ap.add_argument("paths", nargs="*")
    ap.add_argument("-v", "--verbose", action="count", default=0)
    ap.add_argument("-q", "--quiet", action="count", default=0)
    ap.add_argument("-x", "--exitfirst", action="store_true")
    ap.add_argument("--maxfail", type=int, default=0)
    ap.add_argument("-k", dest="keyword", default="")
    ap.add_argument("-m", dest="markexpr", default="")
    ap.add_argument("--collect-only", action="store_true")
    ap.add_argument("--ignore", action="append", default=[])
    ap.add_argument("--tb", default="long")
    ap.add_argument("--durations", type=int, default=0)
    ap.add_argument("-s", action="store_true")
    ap.add_argument("-r", default="")
    opts, _ = ap.parse_known_args(_sys.argv[1:] if args is None else [str(a) for a in args])
    runner = _Runner(Config(opts))
    t0 = _time.time()
    items, results, problems = [], {}, []
    out = _sys.stdout

    def record(kind, node, e=None, reason=""):
        results[kind] = results.get(kind, 0) + 1
        if e is not None:
            problems.append((kind, node, e, _tb.format_exception(e)))
    if _os.getcwd() not in _sys.path:
        _sys.path.insert(0, _os.getcwd())
    for path, node in _find(opts.paths or ["."], opts.ignore):
        try:
            its = _collect(path, runner)
        except _Skipped:
            record("skipped", path)
            continue
        except (Exception, OutcomeException) as e:
            record("error", path, e)
            continue
        if node:
            its = [i for i in its if (i.nodeid.split("::", 1)[1] + "::").startswith(node + "::") or i.nodeid.split("[")[0].endswith("::" + node)]
        items += its
    if opts.keyword:
        items = [i for i in items if _keyword(opts.keyword, i.nodeid.split("::") + [m.name for m in i.marks])]
    if opts.markexpr:
        items = [i for i in items if eval(opts.markexpr, {"__builtins__": {}, **{w: any(m.name == w for m in i.marks) for w in _re.findall(r"\w+", opts.markexpr) if w not in ("and", "or", "not")}})]
    if opts.collect_only:
        for i in items:
            print(i.nodeid)
        print(f"\n{len(items)} tests collected")
        return 0
    if not opts.quiet:
        print(f"collected {len(items)} items\n")
    durations = []
    cur = None
    for n, item in enumerate(items):
        t = _time.time()
        kind, err = "passed", None
        xf = next((m for m in item.iter_markers("xfail") if _condition(m, item)), None)
        try:
            for m in item.iter_markers():
                if m.name == "skip" or m.name == "skipif" and _condition(m, item):
                    raise _Skipped(m.kwargs.get("reason", m.args[0] if m.args and m.name == "skip" else ""))
            runner.execute(item)
            if xf is not None:
                kind = "xpassed"
                if xf.kwargs.get("strict"):
                    kind, err = "failed", _Failed("[XPASS(strict)]")
        except _Skipped:
            kind = "skipped"
        except _XFailed:
            kind = "xfailed"
        except KeyboardInterrupt:
            raise
        except (Exception, OutcomeException, SystemExit) as e:
            kind, err = ("xfailed", None) if xf is not None and (xf.kwargs.get("raises") is None or isinstance(e, xf.kwargs["raises"])) else ("failed", e)
        nx = items[n + 1] if n + 1 < len(items) else None
        try:
            runner.teardown(lambda sk: nx is not None and sk[0] != "function" and sk[1] == runner.key(sk[0], nx))
        except (Exception, OutcomeException) as e:
            record("error", item.nodeid, e)
        record(kind, item.nodeid, err)
        durations.append((_time.time() - t, item.nodeid))
        if opts.verbose:
            print(f"{item.nodeid} {kind.upper()}")
        else:
            if item.path != cur:
                out.write(("\n" if cur else "") + item.path + " ")
                cur = item.path
            out.write({"passed": ".", "failed": "F", "skipped": "s", "xfailed": "x", "xpassed": "X"}[kind])
        out.flush()
        lim = 1 if opts.exitfirst else opts.maxfail
        if lim and results.get("failed", 0) + results.get("error", 0) >= lim:
            break
    print()
    if opts.tb != "no" and opts.tb != "line":
        for kind, node, e, tb in problems:
            print(f"{'_' * 10} {'ERROR' if kind == 'error' else ''} {node} {'_' * 10}")
            print("".join(tb[-12:] if opts.tb == "short" else tb))
    for kind, node, e, tb in problems:
        print(f"{'ERROR' if kind == 'error' else 'FAILED'} {node} - {_short(e)}")
    if opts.durations:
        for d, nid in sorted(durations, reverse=True)[:opts.durations]:
            print(f"{d:.2f}s {nid}")
    order = ("failed", "passed", "skipped", "xfailed", "xpassed", "error")
    s = ", ".join(f"{results[k]} {k}{'s' if k == 'error' and results[k] > 1 else ''}" for k in order if k in results) or "no tests ran"
    print(f"==== {s} in {_time.time() - t0:.2f}s ====")
    return 5 if not results else int(bool(results.get("failed") or results.get("error")))


console_main = main
if __name__ == "__main__":
    # the tests must see this very module, not a second copy
    _sys.modules["pytest"] = _sys.modules["__main__"]
    _sys.exit(main())
