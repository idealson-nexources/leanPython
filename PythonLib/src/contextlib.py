"""Context manager utilities."""
import sys
from abc import ABC, abstractmethod
from functools import wraps
from types import GenericAlias


class AbstractContextManager(ABC):
    __class_getitem__ = classmethod(GenericAlias)

    def __enter__(self):
        return self

    @abstractmethod
    def __exit__(self, exc_type, exc_value, traceback):
        return None

    @classmethod
    def __subclasshook__(cls, C):
        if cls is AbstractContextManager:
            return hasattr(C, "__enter__") and hasattr(C, "__exit__") or NotImplemented
        return NotImplemented


class AbstractAsyncContextManager(ABC):
    __class_getitem__ = classmethod(GenericAlias)

    async def __aenter__(self):
        return self

    @abstractmethod
    async def __aexit__(self, exc_type, exc_value, traceback):
        return None


class ContextDecorator:
    def _recreate_cm(self):
        return self

    def __call__(self, func):
        @wraps(func)
        def inner(*a, **k):
            with self._recreate_cm():
                return func(*a, **k)
        return inner


class AsyncContextDecorator:
    def _recreate_cm(self):
        return self

    def __call__(self, func):
        @wraps(func)
        async def inner(*a, **k):
            async with self._recreate_cm():
                return await func(*a, **k)
        return inner


class _GeneratorCM(ContextDecorator, AbstractContextManager):
    def __init__(self, func, args, kw):
        self.gen = func(*args, **kw)
        self._new = (func, args, kw)
        self.__doc__ = func.__doc__

    def _recreate_cm(self):
        return self.__class__(*self._new)

    def __enter__(self):
        try:
            return next(self.gen)
        except StopIteration:
            raise RuntimeError("generator didn't yield") from None

    def __exit__(self, typ, value, traceback):
        if typ is None:
            try:
                next(self.gen)
            except StopIteration:
                return False
            self.gen.close()
            raise RuntimeError("generator didn't stop")
        if value is None:
            value = typ()
        try:
            self.gen.throw(value)
        except StopIteration as exc:
            return exc is not value
        except RuntimeError as exc:
            if exc is value:
                return False
            if isinstance(value, StopIteration) and exc.__cause__ is value:
                return False
            raise
        except BaseException as exc:
            if exc is not value:
                raise
            return False
        self.gen.close()
        raise RuntimeError("generator didn't stop after throw()")


class _AsyncGeneratorCM(AsyncContextDecorator, AbstractAsyncContextManager):
    def __init__(self, func, args, kw):
        self.gen = func(*args, **kw)
        self._new = (func, args, kw)
        self.__doc__ = func.__doc__

    def _recreate_cm(self):
        return self.__class__(*self._new)

    async def __aenter__(self):
        try:
            return await anext(self.gen)
        except StopAsyncIteration:
            raise RuntimeError("generator didn't yield") from None

    async def __aexit__(self, typ, value, traceback):
        if typ is None:
            try:
                await anext(self.gen)
            except StopAsyncIteration:
                return False
            await self.gen.aclose()
            raise RuntimeError("generator didn't stop")
        if value is None:
            value = typ()
        try:
            await self.gen.athrow(value)
        except StopAsyncIteration as exc:
            return exc is not value
        except RuntimeError as exc:
            if exc is value:
                return False
            if isinstance(value, (StopIteration, StopAsyncIteration)) and exc.__cause__ is value:
                return False
            raise
        except BaseException as exc:
            if exc is not value:
                raise
            return False
        await self.gen.aclose()
        raise RuntimeError("generator didn't stop after athrow()")


def contextmanager(func):
    @wraps(func)
    def helper(*a, **k):
        return _GeneratorCM(func, a, k)
    return helper


def asynccontextmanager(func):
    @wraps(func)
    def helper(*a, **k):
        return _AsyncGeneratorCM(func, a, k)
    return helper


class closing(AbstractContextManager):
    def __init__(self, thing):
        self.thing = thing

    def __enter__(self):
        return self.thing

    def __exit__(self, *exc):
        self.thing.close()


class aclosing(AbstractAsyncContextManager):
    def __init__(self, thing):
        self.thing = thing

    async def __aenter__(self):
        return self.thing

    async def __aexit__(self, *exc):
        await self.thing.aclose()


class suppress(AbstractContextManager):
    def __init__(self, *exceptions):
        self._exceptions = exceptions

    def __enter__(self):
        pass

    def __exit__(self, typ, value, tb):
        if typ is None:
            return False
        if issubclass(typ, self._exceptions):
            return True
        return False


class _Redirect(AbstractContextManager):
    _stream = None

    def __init__(self, new_target):
        self._new = new_target
        self._old = []

    def __enter__(self):
        self._old.append(getattr(sys, self._stream))
        setattr(sys, self._stream, self._new)
        return self._new

    def __exit__(self, *exc):
        setattr(sys, self._stream, self._old.pop())


class redirect_stdout(_Redirect):
    _stream = "stdout"


class redirect_stderr(_Redirect):
    _stream = "stderr"


class nullcontext(AbstractContextManager, AbstractAsyncContextManager):
    def __init__(self, enter_result=None):
        self.enter_result = enter_result

    def __enter__(self):
        return self.enter_result

    def __exit__(self, *exc):
        pass

    async def __aenter__(self):
        return self.enter_result

    async def __aexit__(self, *exc):
        pass


class ExitStack(AbstractContextManager):
    def __init__(self):
        self._cbs = []

    def pop_all(self):
        n = type(self)()
        n._cbs, self._cbs = self._cbs, []
        return n

    def push(self, exit):
        self._cbs.append(exit.__exit__ if hasattr(exit, "__exit__") else exit)
        return exit

    def enter_context(self, cm):
        r = cm.__enter__()
        self._cbs.append(cm.__exit__)
        return r

    def callback(self, f, /, *a, **k):
        self._cbs.append(lambda *exc: f(*a, **k) and False)
        return f

    def __exit__(self, *exc):
        received = exc[0] is not None
        pending = None
        suppressed = False
        while self._cbs:
            cb = self._cbs.pop()
            try:
                if cb(*exc):
                    suppressed = True
                    pending = None
                    exc = (None, None, None)
            except BaseException as e:
                pending = e
                exc = (type(e), e, e.__traceback__)
        if pending is not None:
            raise pending
        return received and suppressed

    def close(self):
        self.__exit__(None, None, None)


class AsyncExitStack(AbstractAsyncContextManager):
    def __init__(self):
        self._cbs = []

    def push(self, exit):
        self._cbs.append((False, exit.__exit__ if hasattr(exit, "__exit__") else exit))
        return exit

    def enter_context(self, cm):
        r = cm.__enter__()
        self._cbs.append((False, cm.__exit__))
        return r

    async def enter_async_context(self, cm):
        r = await cm.__aenter__()
        self._cbs.append((True, cm.__aexit__))
        return r

    def push_async_callback(self, f, /, *a, **k):
        async def cb(*exc):
            await f(*a, **k)
        self._cbs.append((True, cb))
        return f

    def callback(self, f, /, *a, **k):
        self._cbs.append((False, lambda *exc: f(*a, **k) and False))
        return f

    async def __aexit__(self, *exc):
        received = exc[0] is not None
        pending = None
        suppressed = False
        while self._cbs:
            is_async, cb = self._cbs.pop()
            try:
                r = cb(*exc)
                if is_async:
                    r = await r
                if r:
                    suppressed = True
                    pending = None
                    exc = (None, None, None)
            except BaseException as e:
                pending = e
                exc = (type(e), e, e.__traceback__)
        if pending is not None:
            raise pending
        return received and suppressed
