"""Higher-order functions."""
from types import GenericAlias as _GA, MethodType as _MT

WRAPPER_ASSIGNMENTS = ("__module__", "__name__", "__qualname__", "__doc__", "__annotations__", "__type_params__")
WRAPPER_UPDATES = ("__dict__",)


def update_wrapper(wrapper, wrapped, assigned=WRAPPER_ASSIGNMENTS, updated=WRAPPER_UPDATES):
    for a in assigned:
        try:
            v = getattr(wrapped, a)
        except AttributeError:
            continue
        setattr(wrapper, a, v)
    for a in updated:
        getattr(wrapper, a).update(getattr(wrapped, a, {}))
    wrapper.__wrapped__ = wrapped
    return wrapper


def wraps(wrapped, assigned=WRAPPER_ASSIGNMENTS, updated=WRAPPER_UPDATES):
    return lambda w: update_wrapper(w, wrapped, assigned, updated)


_initial = object()


def reduce(function, sequence, initial=_initial, /):
    it = iter(sequence)
    if initial is _initial:
        try:
            value = next(it)
        except StopIteration:
            raise TypeError("reduce() of empty iterable with no initial value") from None
    else:
        value = initial
    for x in it:
        value = function(value, x)
    return value


class partial:
    def __new__(cls, func, /, *args, **kw):
        if not callable(func):
            raise TypeError("the first argument must be callable")
        if isinstance(func, partial):
            args = func.args + args
            kw = {**func.keywords, **kw}
            func = func.func
        self = super().__new__(cls)
        self.func, self.args, self.keywords = func, args, kw
        return self

    def __call__(self, /, *args, **kw):
        return self.func(*self.args, *args, **{**self.keywords, **kw})

    def __repr__(self):
        a = [repr(self.func)] + [repr(x) for x in self.args] + [f"{k}={v!r}" for k, v in self.keywords.items()]
        return f"functools.partial({', '.join(a)})"


class partialmethod:
    def __init__(self, func, /, *args, **kw):
        self.func, self.args, self.keywords = func, args, kw

    def __get__(self, obj, cls=None):
        f = self.func
        if hasattr(f, "__get__"):
            f = f.__get__(obj, cls)
        return partial(f, *self.args, **self.keywords)


def cmp_to_key(mycmp):
    class K:
        __slots__ = ["obj"]
        __hash__ = None

        def __init__(self, obj):
            self.obj = obj

        def __lt__(self, o):
            return mycmp(self.obj, o.obj) < 0

        def __gt__(self, o):
            return mycmp(self.obj, o.obj) > 0

        def __eq__(self, o):
            return mycmp(self.obj, o.obj) == 0

        def __le__(self, o):
            return mycmp(self.obj, o.obj) <= 0

        def __ge__(self, o):
            return mycmp(self.obj, o.obj) >= 0
    return K


def total_ordering(cls):
    roots = [n for n in ("__lt__", "__gt__", "__le__", "__ge__") if getattr(cls, n, None) is not None]
    if not roots:
        raise ValueError("must define at least one ordering operation: < > <= >=")
    root = "__lt__" if "__lt__" in roots else "__le__" if "__le__" in roots else "__gt__" if "__gt__" in roots else "__ge__"
    base = getattr(cls, root)

    def neg(r):
        return r if r is NotImplemented else not r

    def and_ne(self, o, r):
        return r if r is NotImplemented else r and self != o

    def or_eq(self, o, r):
        return r if r is NotImplemented else r or self == o
    ops = {
        "__lt__": {"__gt__": lambda s, o: _nand(s, o, base(s, o)), "__le__": lambda s, o: or_eq(s, o, base(s, o)), "__ge__": lambda s, o: neg(base(s, o))},
        "__le__": {"__ge__": lambda s, o: _nor(s, o, base(s, o)), "__lt__": lambda s, o: and_ne(s, o, base(s, o)), "__gt__": lambda s, o: neg(base(s, o))},
        "__gt__": {"__lt__": lambda s, o: _nand(s, o, base(s, o)), "__ge__": lambda s, o: or_eq(s, o, base(s, o)), "__le__": lambda s, o: neg(base(s, o))},
        "__ge__": {"__le__": lambda s, o: _nor(s, o, base(s, o)), "__gt__": lambda s, o: and_ne(s, o, base(s, o)), "__lt__": lambda s, o: neg(base(s, o))},
    }[root]
    for n, f in ops.items():
        if n not in roots:
            f.__name__ = n
            setattr(cls, n, f)
    return cls


def _nand(s, o, r):
    return r if r is NotImplemented else not r and s != o


def _nor(s, o, r):
    return r if r is NotImplemented else not r or s == o


from collections import namedtuple as _nt
_CacheInfo = _nt("CacheInfo", ["hits", "misses", "maxsize", "currsize"])
_mark = object()


class _lru_wrapper:
    def __init__(self, func, maxsize, typed):
        self._f, self._max, self._typed = func, maxsize, typed
        self._cache = {}
        self._hits = self._misses = 0
        update_wrapper(self, func)

    def __call__(self, *args, **kw):
        if kw:
            key = args + (_mark,) + tuple(kw.items())
        elif len(args) == 1 and type(args[0]) in (int, str):
            key = args[0]
        else:
            key = args
        if self._typed:
            key = (key, tuple(type(a) for a in args), tuple(type(v) for v in kw.values()))
        cache = self._cache
        r = cache.get(key, _mark)
        if r is not _mark:
            self._hits += 1
            if self._max is not None:
                del cache[key]
                cache[key] = r
            return r
        self._misses += 1
        r = self._f(*args, **kw)
        if self._max is None:
            cache[key] = r
        elif self._max > 0:
            if key not in cache and len(cache) >= self._max:
                del cache[next(iter(cache))]
            cache[key] = r
        return r

    def __get__(self, obj, cls=None):
        return self if obj is None else _MT(self, obj)

    def cache_info(self):
        return _CacheInfo(self._hits, self._misses, self._max, len(self._cache))

    def cache_clear(self):
        self._cache.clear()
        self._hits = self._misses = 0

    def cache_parameters(self):
        return {"maxsize": self._max, "typed": self._typed}

    def __repr__(self):
        return repr(self._f)


def lru_cache(maxsize=128, typed=False):
    if callable(maxsize):
        return _lru_wrapper(maxsize, 128, typed)
    if maxsize is not None and maxsize < 0:
        maxsize = 0
    return lambda f: _lru_wrapper(f, maxsize, typed)


def cache(f):
    return lru_cache(maxsize=None)(f)


class cached_property:
    def __init__(self, func):
        self.func = func
        self.attrname = None
        self.__doc__ = func.__doc__

    def __set_name__(self, owner, name):
        self.attrname = name

    def __get__(self, obj, owner=None):
        if obj is None:
            return self
        if self.attrname is None:
            raise TypeError("Cannot use cached_property instance without calling __set_name__ on it.")
        d = obj.__dict__
        if self.attrname in d:
            return d[self.attrname]
        v = d[self.attrname] = self.func(obj)
        return v
    __class_getitem__ = classmethod(_GA)


def _find_impl(cls, registry):
    for c in cls.__mro__:
        if c in registry and c is not object:
            return registry[c]
    best = None
    for c in registry:
        if c is not object and issubclass(cls, c) and (best is None or issubclass(c, best)):
            best = c
    return registry[best if best is not None else object]


def singledispatch(func):
    registry = {object: func}

    def dispatch(cls):
        return _find_impl(cls, registry)

    def register(cls, func=None):
        import typing
        if func is None:
            if isinstance(cls, type) or typing.get_origin(cls) is not None:
                return lambda f: register(cls, f)
            func = cls
            hints = typing.get_type_hints(func)
            hints.pop("return", None)
            if not hints:
                raise TypeError(f"Invalid first argument to `register()`: {func!r}. Use either `@register(some_class)` or plain `@register` on an annotated function.")
            cls = next(iter(hints.values()))
        for c in typing.get_args(cls) or (cls,):
            registry[c] = func
        return func

    def wrapper(*args, **kw):
        if not args:
            raise TypeError(f"{func.__name__} requires at least 1 positional argument")
        return dispatch(type(args[0]))(*args, **kw)
    wrapper.register = register
    wrapper.dispatch = dispatch
    wrapper.registry = registry
    update_wrapper(wrapper, func)
    return wrapper


class singledispatchmethod:
    def __init__(self, func):
        self.dispatcher = singledispatch(func)
        self.func = func

    def register(self, cls, method=None):
        return self.dispatcher.register(cls, func=method)

    def __get__(self, obj, cls=None):
        def _method(*args, **kw):
            f = self.dispatcher.dispatch(type(args[0]))
            return f.__get__(obj, cls)(*args, **kw)
        _method.register = self.register
        return _method
