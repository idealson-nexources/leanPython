"""Abstract base classes."""


def abstractmethod(f):
    f.__isabstractmethod__ = True
    return f


class ABCMeta(type):
    def __new__(mcls, name, bases, ns, /, **kw):
        cls = super().__new__(mcls, name, bases, ns, **kw)
        update_abstractmethods(cls)
        cls._abc_registry = []
        return cls

    def register(cls, sub):
        cls._abc_registry.append(sub)
        return sub

    def __instancecheck__(cls, obj):
        return cls.__subclasscheck__(type(obj))

    def __subclasscheck__(cls, sub):
        if not isinstance(sub, type):
            raise TypeError("issubclass() arg 1 must be a class")
        r = cls.__subclasshook__(sub)
        if r is not NotImplemented:
            return r
        if type.__subclasscheck__(cls, sub):
            return True
        for c in cls.__dict__.get("_abc_registry", ()):
            if issubclass(sub, c):
                return True
        for c in type.__subclasses__(cls):
            if c is not sub and c.__dict__.get("_abc_registry") and issubclass(sub, c):
                return True
        return False


def update_abstractmethods(cls):
    names = {n for n, v in list(cls.__dict__.items()) if getattr(v, "__isabstractmethod__", False)}
    for b in cls.__bases__:
        for n in getattr(b, "__abstractmethods__", ()):
            if getattr(getattr(cls, n, None), "__isabstractmethod__", False):
                names.add(n)
    cls.__abstractmethods__ = frozenset(names)
    return cls


class ABC(metaclass=ABCMeta):
    __slots__ = ()


def get_cache_token():
    return 0


