"""Mock objects."""
import asyncio as _aio
import contextlib as _ctx
import functools as _ft
import sys as _sys


class _Sentinel:
    def __init__(self, n): self.name = n
    def __repr__(self): return f"sentinel.{self.name}"


class _Sentinels:
    def __getattr__(self, n):
        if n.startswith("__"):
            raise AttributeError(n)
        self.__dict__[n] = r = _Sentinel(n)
        return r


sentinel = _Sentinels()
DEFAULT = sentinel.DEFAULT
_missing = sentinel.MISSING


class _Any:
    def __eq__(self, o): return True
    def __ne__(self, o): return False
    def __repr__(self): return "<ANY>"


ANY = _Any()


class _Call(tuple):
    def __new__(cls, name="", args=(), kwargs=None):
        return tuple.__new__(cls, (name, tuple(args), kwargs or {}))

    @property
    def args(self): return self[1]
    @property
    def kwargs(self): return self[2]

    def __call__(self, *a, **k):
        return _Call(self[0], a, k)

    def __getattr__(self, n):
        if n.startswith("__"):
            raise AttributeError(n)
        return _Call(f"{self[0]}.{n}" if self[0] else n)

    def __eq__(self, o):
        if isinstance(o, _Call):
            return (not self[0] or not o[0] or self[0] == o[0]) and self[1] == o[1] and self[2] == o[2]
        if isinstance(o, tuple):
            if len(o) == 2:
                return (self[1], self[2]) == o if isinstance(o[0], tuple) else (self[0], self[1]) == o
            return tuple(self) == o
        return NotImplemented

    __hash__ = None

    def __iter__(self):
        return iter((self[1], self[2])) if not self[0] else tuple.__iter__(self)

    def __getitem__(self, i):
        t = tuple.__getitem__(self, slice(None))
        return t[i]

    def __repr__(self):
        a = ", ".join([repr(x) for x in self[1]] + [f"{k}={v!r}" for k, v in self[2].items()])
        return f"call{'.' + self[0] if self[0] else ''}({a})"


call = _Call()


class _CallArgs(_Call):
    """`call_args`: indexable as `(args, kwargs)`."""

    def __getitem__(self, i):
        return (self.args, self.kwargs)[i]

    @property
    def args(self): return tuple.__getitem__(self, 1)
    @property
    def kwargs(self): return tuple.__getitem__(self, 2)

    def __iter__(self):
        return iter((self.args, self.kwargs))

    def __eq__(self, o):
        if isinstance(o, _Call):
            return self.args == o.args and self.kwargs == o.kwargs
        return (self.args, self.kwargs) == tuple(o) if isinstance(o, tuple) else NotImplemented

    __hash__ = None

    def __repr__(self):
        a = ", ".join([repr(x) for x in self.args] + [f"{k}={v!r}" for k, v in self.kwargs.items()])
        return f"call({a})"


_OWN = {"return_value", "side_effect", "called", "call_count", "call_args", "call_args_list", "mock_calls", "method_calls", "await_count", "await_args",
        "await_args_list"}


class NonCallableMock:
    def __init__(self, spec=None, side_effect=None, return_value=DEFAULT, wraps=None, name=None, spec_set=None, **kw):
        d = self.__dict__
        spec = spec if spec is not None else spec_set
        d["_spec"] = None if spec is None else set(spec if isinstance(spec, (list, tuple)) else dir(spec)) | set(getattr(spec, "__annotations__", {}))
        d["_spec_class"] = None if spec is None or isinstance(spec, (list, tuple)) else spec if isinstance(spec, type) else type(spec)
        d["_children"], d["_name"], d["_parent"], d["_wraps"] = {}, name, None, wraps
        d["side_effect"], d["_rv"] = side_effect, return_value
        self.reset_mock()
        for k, v in kw.items():
            t = self
            *p, last = k.split(".")
            for x in p:
                t = getattr(t, x)
            setattr(t, last, v)

    @property
    def __class__(self):
        c = self.__dict__.get("_spec_class")
        return type(self) if c is None else c

    @__class__.setter
    def __class__(self, c):
        self.__dict__["_spec_class"] = c

    def reset_mock(self, *, return_value=False, side_effect=False):
        self.__dict__.update(called=False, call_count=0, call_args=None, call_args_list=[], mock_calls=[], method_calls=[], await_count=0,
                             await_args=None, await_args_list=[])
        for c in self.__dict__["_children"].values():
            if isinstance(c, NonCallableMock):
                c.reset_mock()

    def _child(self, name):
        cls = type(self)
        c = (MagicMock if issubclass(cls, AsyncMock) and False else cls)()
        c.__dict__["_name"], c.__dict__["_parent"] = name, self
        return c

    @property
    def return_value(self):
        if self.__dict__["_rv"] is DEFAULT:
            c = MagicMock() if isinstance(self, (MagicMock, AsyncMock)) else Mock()
            c.__dict__["_name"], c.__dict__["_parent"] = "()", self
            self.__dict__["_rv"] = c
        return self.__dict__["_rv"]

    @return_value.setter
    def return_value(self, v):
        self.__dict__["_rv"] = v

    def configure_mock(self, **kw):
        for k, v in kw.items():
            setattr(self, k, v)

    def attach_mock(self, m, name):
        m.__dict__["_parent"], m.__dict__["_name"] = self, name
        setattr(self, name, m)

    def __getattr__(self, n):
        d = self.__dict__
        if n.startswith("__") and n.endswith("__") or n.startswith(("assert", "assret", "asert")):
            raise AttributeError(n)
        if d["_spec"] is not None and n not in d["_spec"]:
            raise AttributeError(f"Mock object has no attribute {n!r}")
        c = d["_children"].get(n)
        if c is _missing:
            raise AttributeError(n)
        if c is None:
            c = d["_children"][n] = self._child(n)
        return c

    def __setattr__(self, n, v):
        if n == "return_value":
            self.__dict__["_rv"] = v
        elif n in _OWN:
            self.__dict__[n] = v
        elif n.startswith("__") and n.endswith("__"):
            f = v
            setattr(_own_class(self), n, f if isinstance(f, NonCallableMock) and False else (lambda s, *a, **k: f(*a, **k)) if callable(f) else f)
        else:
            self.__dict__["_children"][n] = v
            self.__dict__[n] = v

    def __delattr__(self, n):
        self.__dict__.pop(n, None)
        self.__dict__["_children"][n] = _missing

    def __repr__(self):
        n = self.__dict__.get("_name")
        return f"<{type(self).__name__}{f' name={n!r}' if n else ''} id='{id(self)}'>"

    # -- assertions
    def _label(self):
        return self.__dict__["_name"] or "mock"

    def assert_called(self):
        if not self.call_count:
            raise AssertionError(f"Expected '{self._label()}' to have been called.")

    def assert_called_once(self):
        if self.call_count != 1:
            raise AssertionError(f"Expected '{self._label()}' to have been called once. Called {self.call_count} times.")

    def assert_not_called(self):
        if self.call_count:
            raise AssertionError(f"Expected '{self._label()}' to not have been called. Called {self.call_count} times.\nCalls: {self.mock_calls}.")

    def assert_called_with(self, *a, **k):
        e = _CallArgs("", a, k)
        if self.call_args is None:
            raise AssertionError(f"expected call not found.\nExpected: {self._label()}{repr(e)[4:]}\n  Actual: not called.")
        if self.call_args != e:
            raise AssertionError(f"expected call not found.\nExpected: {self._label()}{repr(e)[4:]}\n  Actual: {self._label()}{repr(self.call_args)[4:]}")

    def assert_called_once_with(self, *a, **k):
        if self.call_count != 1:
            raise AssertionError(f"Expected '{self._label()}' to be called once. Called {self.call_count} times.")
        self.assert_called_with(*a, **k)

    def assert_any_call(self, *a, **k):
        e = _CallArgs("", a, k)
        if e not in self.call_args_list:
            raise AssertionError(f"{self._label()}{repr(e)[4:]} call not found")

    def assert_has_calls(self, calls, any_order=False):
        calls, all_ = list(calls), list(self.mock_calls)
        if any_order:
            for c in calls:
                if c not in all_:
                    raise AssertionError(f"{c!r} not all found in call list")
                all_.remove(c)
        elif not any(all_[i:i + len(calls)] == calls for i in range(len(all_) - len(calls) + 1)):
            raise AssertionError(f"Calls not found.\nExpected: {calls}\n  Actual: {all_}")

    def _await(self, ok, msg):
        if not ok:
            raise AssertionError(msg)

    def assert_awaited(self): self._await(self.await_count, f"Expected {self._label()} to have been awaited.")
    def assert_awaited_once(self): self._await(self.await_count == 1, f"Expected {self._label()} to have been awaited once. Awaited {self.await_count} times.")
    def assert_not_awaited(self): self._await(not self.await_count, f"Expected {self._label()} to not have been awaited. Awaited {self.await_count} times.")

    def assert_awaited_with(self, *a, **k):
        self._await(self.await_args == _CallArgs("", a, k), f"expected await not found.\nExpected: {_CallArgs('', a, k)}\n  Actual: {self.await_args}")

    def assert_awaited_once_with(self, *a, **k):
        self.assert_awaited_once()
        self.assert_awaited_with(*a, **k)

    def assert_any_await(self, *a, **k):
        self._await(_CallArgs("", a, k) in self.await_args_list, f"{_CallArgs('', a, k)} await not found")

    # -- calling
    def _record(self, a, k):
        d = self.__dict__
        d["called"] = True
        d["call_count"] += 1
        d["call_args"] = c = _CallArgs("", a, k)
        d["call_args_list"].append(c)
        d["mock_calls"].append(_Call("", a, k))
        n, p = d["_name"], d["_parent"]
        while p is not None:
            p.__dict__["mock_calls"].append(_Call(n, a, k))
            if "()" not in (n or ""):
                p.__dict__["method_calls"].append(_Call(n, a, k))
            pn = p.__dict__["_name"]
            n, p = (f"{pn}{'' if n.startswith('()') else '.'}{n}" if pn else n), p.__dict__["_parent"]

    def _result(self, a, k):
        s = self.side_effect
        if s is not None:
            if isinstance(s, BaseException) or isinstance(s, type) and issubclass(s, BaseException):
                raise s
            if not callable(s):
                if not hasattr(s, "__next__"):
                    s = self.__dict__["side_effect"] = iter(s)
                r = next(s)
                if isinstance(r, BaseException) or isinstance(r, type) and issubclass(r, BaseException):
                    raise r
            else:
                r = s(*a, **k)
            if r is not DEFAULT:
                return r
        if self.__dict__["_rv"] is DEFAULT and self.__dict__["_wraps"] is not None:
            return self.__dict__["_wraps"](*a, **k)
        return self.return_value


def _own_class(m):
    """Give the mock a class of its own so that magic methods can be configured."""
    c = type(m)
    if not c.__dict__.get("_private_class"):
        n = type(c.__name__, (c,), {"_private_class": True})
        object.__setattr__(m, "__class__", n)
        return n
    return c


class Mock(NonCallableMock):
    def __call__(self, /, *a, **k):
        self._record(a, k)
        return self._result(a, k)


class _Magic:
    def __len__(self): return 0
    def __iter__(self): return iter(())
    def __contains__(self, x): return False
    def __bool__(self): return True
    def __int__(self): return 1
    def __float__(self): return 1.0
    def __index__(self): return 1
    def __hash__(self): return id(self) >> 4
    def __eq__(self, o): return self is o
    def __enter__(self): return self._magic("__enter__")
    def __exit__(self, *a): return False
    async def __aenter__(self): return self._magic("__aenter__")
    async def __aexit__(self, *a): return False
    def __getitem__(self, k): return self._magic("__getitem__")
    def __setitem__(self, k, v): pass
    def __delitem__(self, k): pass

    def _magic(self, n):
        c = self.__dict__["_children"].get(n)
        if c is None:
            c = self.__dict__["_children"][n] = MagicMock()
        return c


class MagicMock(_Magic, Mock):
    pass


class NonCallableMagicMock(_Magic, NonCallableMock):
    pass


class AsyncMock(_Magic, NonCallableMock):
    async def __call__(self, /, *a, **k):
        self._record(a, k)
        d = self.__dict__
        d["await_count"] += 1
        d["await_args"] = c = _CallArgs("", a, k)
        d["await_args_list"].append(c)
        r = self._result(a, k)
        if _aio.iscoroutine(r):
            r = await r
        return r


class PropertyMock(Mock):
    def __get__(self, o, t=None): return self()
    def __set__(self, o, v): self(v)


def create_autospec(spec, spec_set=False, instance=False, **kw):
    m = MagicMock(spec=spec, **kw)
    return m


def seal(m): pass


def mock_open(mock=None, read_data=""):
    import io
    m = mock or MagicMock(name="open")
    m.side_effect = lambda *a, **k: io.StringIO(read_data) if isinstance(read_data, str) else io.BytesIO(read_data)
    return m


class _Patch:
    def __init__(self, get, name, new, new_callable, create, kw):
        self._get, self._name, self._new, self._nc, self._create, self._kw = get, name, new, new_callable, create, kw

    def __enter__(self):
        t = self._t = self._get()
        self._local = self._name in getattr(t, "__dict__", {})
        old = self._old = t.__dict__[self._name] if self._local and isinstance(t, type) else getattr(t, self._name, _missing)
        if old is _missing and not self._create:
            raise AttributeError(f"{t!r} does not have the attribute {self._name!r}")
        new = self._new
        if new is DEFAULT:
            import inspect
            cls = self._nc or (AsyncMock if inspect.iscoroutinefunction(getattr(t, self._name, None)) else MagicMock)
            kw = dict(self._kw)
            if kw.get("spec") is True or kw.pop("autospec", None):
                kw["spec"] = old
            new = cls(**kw)
            if isinstance(new, NonCallableMock) and new._name is None:
                new.__dict__["_name"] = self._name
        setattr(t, self._name, new)
        return new

    def __exit__(self, *a):
        if self._local or not isinstance(self._t, type) and self._old is not _missing:
            setattr(self._t, self._name, self._old)
        else:
            delattr(self._t, self._name)
        return False

    start = __enter__

    def stop(self):
        self.__exit__()

    def __call__(self, f):
        if isinstance(f, type):
            for n, v in list(f.__dict__.items()):
                if n.startswith("test") and callable(v):
                    setattr(f, n, self(v))
            return f
        import inspect
        pass_ = self._new is DEFAULT
        if inspect.iscoroutinefunction(f):
            @_ft.wraps(f)
            async def w(*a, **k):
                with self as m:
                    return await f(*a, *((m,) if pass_ else ()), **k)
        else:
            @_ft.wraps(f)
            def w(*a, **k):
                with self as m:
                    return f(*a, *((m,) if pass_ else ()), **k)
        return w


def _import(path):
    o, *parts = path.split(".")
    m = __import__(o)
    for p in parts:
        o += "." + p
        if not hasattr(m, p):
            __import__(o)
        m = getattr(m, p)
    return m


def patch(target, new=DEFAULT, spec=None, create=False, spec_set=None, autospec=None, new_callable=None, **kw):
    path, _, name = target.rpartition(".")
    if spec is not None:
        kw["spec"] = spec
    if autospec:
        kw["autospec"] = autospec
    return _Patch(lambda: _import(path), name, new, new_callable, create, kw)


def _patch_object(target, attribute, new=DEFAULT, spec=None, create=False, spec_set=None, autospec=None, new_callable=None, **kw):
    if spec is not None:
        kw["spec"] = spec
    if autospec:
        kw["autospec"] = autospec
    return _Patch(lambda: target, attribute, new, new_callable, create, kw)


class _PatchDict:
    def __init__(self, in_dict, values=(), clear=False, **kw):
        self.d, self.values, self.clear = in_dict, {**dict(values), **kw}, clear

    def __enter__(self):
        if isinstance(self.d, str):
            self.d = _import(self.d)
        self.old = dict(self.d)
        if self.clear:
            self.d.clear()
        self.d.update(self.values)
        return self.d

    def __exit__(self, *a):
        self.d.clear()
        self.d.update(self.old)
        return False

    start = __enter__

    def stop(self):
        self.__exit__()

    def __call__(self, f):
        @_ft.wraps(f)
        def w(*a, **k):
            with self:
                return f(*a, **k)
        return w


@_ctx.contextmanager
def _patch_multiple(target, **kw):
    ps = [_patch_object(target, k, v) for k, v in kw.items()]
    r = {p._name: p.start() for p in ps}
    try:
        yield r
    finally:
        for p in reversed(ps):
            p.stop()


patch.object, patch.dict, patch.multiple = _patch_object, _PatchDict, _patch_multiple
