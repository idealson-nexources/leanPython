"""Names for interpreter types."""
import sys

FunctionType = LambdaType = type(lambda: None)
BuiltinFunctionType = BuiltinMethodType = type(len)
MethodType = type((lambda self: 0).__get__(1, int))
ModuleType = type(sys)
GeneratorType = type((lambda: (yield))())
NoneType = type(None)
EllipsisType = type(...)
NotImplementedType = type(NotImplemented)


async def _c():
    pass


async def _ag():
    yield


CoroutineType = type(_c())
AsyncGeneratorType = type(_ag())


class CodeType:
    pass


class TracebackType:
    pass


class FrameType:
    pass


class CellType:
    pass


GetSetDescriptorType = MemberDescriptorType = type("getset_descriptor", (), {})
WrapperDescriptorType = MethodWrapperType = MethodDescriptorType = BuiltinFunctionType


class GenericAlias:
    __is_type_form__ = True

    def __init__(self, origin, args):
        if not isinstance(args, tuple):
            args = (args,)
        self.__origin__ = origin
        self.__args__ = args

    @property
    def __parameters__(self):
        import typing
        return typing._params(self.__args__)

    def __call__(self, *a, **k):
        obj = self.__origin__(*a, **k)
        try:
            obj.__orig_class__ = self
        except (AttributeError, TypeError):
            pass
        return obj

    def __mro_entries__(self, bases):
        return (self.__origin__,)

    def __getattr__(self, name):
        if name.startswith("__") and name.endswith("__"):
            raise AttributeError(name)
        return getattr(self.__origin__, name)

    def __getitem__(self, args):
        import typing
        return typing._subst(self, args)

    def __eq__(self, other):
        return isinstance(other, GenericAlias) and self.__origin__ == other.__origin__ and self.__args__ == other.__args__

    def __hash__(self):
        return hash((self.__origin__, self.__args__))

    def __iter__(self):
        import typing
        yield typing.Unpack[self]

    def __repr__(self):
        import typing
        o = self.__origin__
        return typing._type_repr(o) + "[" + (", ".join(typing._type_repr(a) for a in self.__args__) or "()") + "]"

    def __instancecheck__(self, obj):
        raise TypeError("isinstance() argument 2 cannot be a parameterized generic")

    def __subclasscheck__(self, cls):
        raise TypeError("issubclass() argument 2 cannot be a parameterized generic")

    def __or__(self, other):
        import typing
        return typing._union(self, other)

    def __ror__(self, other):
        import typing
        return typing._union(other, self)


class MappingProxyType:
    def __init__(self, mapping):
        self._m = mapping

    def __getitem__(self, k):
        return self._m[k]

    def __iter__(self):
        return iter(self._m)

    def __len__(self):
        return len(self._m)

    def __contains__(self, k):
        return k in self._m

    def __repr__(self):
        return f"mappingproxy({self._m!r})"

    def __eq__(self, o):
        return self._m == (o._m if isinstance(o, MappingProxyType) else o)

    def __or__(self, o):
        return self._m | (o._m if isinstance(o, MappingProxyType) else o)
    __hash__ = None

    def __getattr__(self, n):
        if n in ("get", "keys", "values", "items", "copy"):
            return getattr(self._m, n)
        raise AttributeError(f"'mappingproxy' object has no attribute '{n}'")


class SimpleNamespace:
    def __init__(self, /, **kw):
        self.__dict__.update(kw)

    def __repr__(self):
        n = "namespace" if type(self) is SimpleNamespace else type(self).__name__
        return f"{n}({', '.join(f'{k}={v!r}' for k, v in self.__dict__.items())})"

    def __eq__(self, o):
        if isinstance(o, SimpleNamespace):
            return self.__dict__ == o.__dict__
        return NotImplemented


class DynamicClassAttribute:
    def __init__(self, fget=None, fset=None, fdel=None, doc=None):
        self.fget = fget

    def __get__(self, obj, cls=None):
        if obj is None:
            raise AttributeError
        return self.fget(obj)


def new_class(name, bases=(), kwds=None, exec_body=None):
    kwds = dict(kwds or {})
    resolved = resolve_bases(bases)
    meta = kwds.pop("metaclass", None)
    if meta is None:
        meta = type(resolved[0]) if resolved else type
        for b in resolved:
            if issubclass(type(b), meta):
                meta = type(b)
    ns = meta.__prepare__(name, resolved, **kwds)
    if exec_body:
        exec_body(ns)
    if resolved is not bases:
        ns["__orig_bases__"] = tuple(bases)
    return meta(name, resolved, ns, **kwds)


def resolve_bases(bases):
    out = []
    changed = False
    for b in bases:
        if not isinstance(b, type) and hasattr(b, "__mro_entries__"):
            out.extend(b.__mro_entries__(bases))
            changed = True
        else:
            out.append(b)
    return tuple(out) if changed else bases


def get_original_bases(cls):
    return cls.__dict__.get("__orig_bases__", cls.__bases__)


def coroutine(f):
    return f


def __getattr__(name):
    if name == "UnionType":
        import typing
        return typing._UnionAlias
    raise AttributeError(f"module 'types' has no attribute '{name}'")
