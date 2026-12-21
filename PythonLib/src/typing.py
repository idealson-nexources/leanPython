"""Type hints."""
import sys
import types
import collections.abc as _abc
from types import GenericAlias
from abc import ABCMeta, abstractmethod

TYPE_CHECKING = False


def _type_repr(t):
    if t is ...:
        return "..."
    if t is None or t is type(None):
        return "None"
    if isinstance(t, type) and not isinstance(t, GenericAlias):
        return t.__qualname__ if t.__module__ == "builtins" else f"{t.__module__}.{t.__qualname__}"
    if isinstance(t, (list, tuple)):
        return "[" + ", ".join(map(_type_repr, t)) + "]"
    if isinstance(t, types.FunctionType):
        return t.__name__
    return repr(t)


class _Form:
    """Base of typing constructs; supports `|`."""
    __is_type_form__ = True

    def __or__(self, other):
        return _union(self, other)

    def __ror__(self, other):
        return _union(other, self)


class _SpecialForm(_Form):
    def __init__(self, name, get=None):
        self._name = name
        self._get = get

    def __repr__(self):
        return "typing." + self._name

    def __getitem__(self, item):
        if self._get is None:
            raise TypeError(f"{self!r} is not subscriptable")
        return self._get(self, item)

    def __call__(self, *a, **k):
        raise TypeError(f"Cannot instantiate {self!r}")

    def __mro_entries__(self, bases):
        raise TypeError(f"Cannot subclass {self!r}")

    def __instancecheck__(self, obj):
        raise TypeError(f"{self!r} cannot be used with isinstance()")

    def __subclasscheck__(self, cls):
        raise TypeError(f"{self!r} cannot be used with issubclass()")

    def __hash__(self):
        return hash(self._name)

    def __eq__(self, o):
        return self is o


class _Alias(_Form, GenericAlias):
    """Subscripted typing form such as `Optional[int]` or `List[int]`."""

    def __init__(self, origin, args, name=None):
        self.__origin__ = origin
        self.__args__ = args if isinstance(args, tuple) else (args,)
        self._name = name

    def __repr__(self):
        if self._name is None:
            return GenericAlias.__repr__(self)
        args = self.__args__
        if self._name == "Callable":
            if args[0] is ...:
                return f"typing.Callable[..., {_type_repr(args[-1])}]"
            return f"typing.Callable[[{', '.join(map(_type_repr, args[:-1]))}], {_type_repr(args[-1])}]"
        if self._name == "Literal":
            return f"typing.Literal[{', '.join(map(repr, args))}]"
        return f"typing.{self._name}[{', '.join(map(_type_repr, args)) or '()'}]"

    def __hash__(self):
        return hash((self.__origin__, self.__args__))

    def __eq__(self, o):
        return isinstance(o, _Alias) and self.__origin__ == o.__origin__ and self.__args__ == o.__args__


class _UnionAlias(_Alias):
    def __repr__(self):
        args = self.__args__
        if self._pipe:
            return " | ".join(map(_type_repr, args))
        if len(args) == 2 and type(None) in args:
            return f"typing.Optional[{_type_repr(args[0] if args[1] is type(None) else args[1])}]"
        return f"typing.Union[{', '.join('None' if a is type(None) else _type_repr(a) for a in args)}]"

    def __eq__(self, o):
        return isinstance(o, _UnionAlias) and set(self.__args__) == set(o.__args__)

    def __hash__(self):
        return hash(frozenset(self.__args__))

    def __instancecheck__(self, obj):
        return any(isinstance(obj, a) for a in self.__args__)

    def __subclasscheck__(self, cls):
        return any(issubclass(cls, a) for a in self.__args__)


def _conv(t):
    if t is None:
        return type(None)
    if isinstance(t, str):
        return ForwardRef(t)
    return t


def _mk_union(args, pipe):
    flat = []
    for a in args:
        a = _conv(a)
        for x in (a.__args__ if isinstance(a, _UnionAlias) else (a,)):
            if x not in flat:
                flat.append(x)
    if len(flat) == 1:
        return flat[0]
    r = _UnionAlias(Union, tuple(flat), "Union")
    r._pipe = pipe
    return r


def _union(a, b):
    return _mk_union((a, b), True)


def _tuplify(x):
    return x if isinstance(x, tuple) else (x,)


Union = _SpecialForm("Union", lambda s, i: _mk_union(_tuplify(i), False))
Optional = _SpecialForm("Optional", lambda s, i: _mk_union((i, None), False))
Any = None


class _AnyMeta(type):
    def __instancecheck__(cls, obj):
        if cls is Any:
            raise TypeError("typing.Any cannot be used with isinstance()")
        return type.__instancecheck__(cls, obj)

    def __repr__(cls):
        return "typing.Any" if cls is Any else type.__repr__(cls)


class Any(metaclass=_AnyMeta):
    def __new__(cls, *a, **k):
        if cls is Any:
            raise TypeError("Any cannot be instantiated")
        return super().__new__(cls)


def _simple(name):
    return _SpecialForm(name, lambda s, i: _Alias(s, tuple(map(_conv, _tuplify(i))), name))


NoReturn = _SpecialForm("NoReturn")
Never = _SpecialForm("Never")
Self = _SpecialForm("Self")
LiteralString = _SpecialForm("LiteralString")
TypeAlias = _SpecialForm("TypeAlias")
ClassVar = _simple("ClassVar")
Final = _simple("Final")
Required = _simple("Required")
NotRequired = _simple("NotRequired")
ReadOnly = _simple("ReadOnly")
Unpack = _simple("Unpack")
TypeGuard = _simple("TypeGuard")
TypeIs = _simple("TypeIs")
Concatenate = _simple("Concatenate")


def _literal(s, i):
    out = []
    for x in _tuplify(i):
        for y in (x.__args__ if isinstance(x, _Alias) and x._name == "Literal" else (x,)):
            if not any(type(y) is type(z) and y == z for z in out):
                out.append(y)
    return _Alias(s, tuple(out), "Literal")


Literal = _SpecialForm("Literal", _literal)


class _AnnotatedAlias(_Alias):
    def __init__(self, origin, metadata):
        if isinstance(origin, _AnnotatedAlias):
            metadata = origin.__metadata__ + metadata
            origin = origin.__origin__
        super().__init__(origin, (origin,), "Annotated")
        self.__metadata__ = metadata

    def __repr__(self):
        return f"typing.Annotated[{_type_repr(self.__origin__)}, {', '.join(map(repr, self.__metadata__))}]"

    def __eq__(self, o):
        return isinstance(o, _AnnotatedAlias) and self.__origin__ == o.__origin__ and self.__metadata__ == o.__metadata__

    def __hash__(self):
        return hash((self.__origin__, self.__metadata__))


class Annotated:
    def __new__(cls, *a, **k):
        raise TypeError("Type Annotated cannot be instantiated.")

    def __class_getitem__(cls, params):
        if not isinstance(params, tuple) or len(params) < 2:
            raise TypeError("Annotated[...] should be used with at least two arguments (a type and an annotation).")
        return _AnnotatedAlias(_conv(params[0]), params[1:])


class ForwardRef(_Form):
    def __init__(self, arg, is_argument=True, module=None, *, is_class=False):
        self.__forward_arg__ = arg
        self.__forward_module__ = module

    def __repr__(self):
        return f"ForwardRef({self.__forward_arg__!r})"

    def __eq__(self, o):
        return isinstance(o, ForwardRef) and self.__forward_arg__ == o.__forward_arg__

    def __hash__(self):
        return hash(self.__forward_arg__)


class _TypeVarLike(_Form):
    def __repr__(self):
        if self.__infer_variance__:
            return self.__name__
        return ("+" if self.__covariant__ else "-" if self.__contravariant__ else "~") + self.__name__


class TypeVar(_TypeVarLike):
    def __init__(self, name, *constraints, bound=None, covariant=False, contravariant=False, default=None, infer_variance=False):
        self.__name__ = name
        self.__constraints__ = constraints
        self.__bound__ = _conv(bound) if bound is not None else None
        self.__covariant__ = covariant
        self.__contravariant__ = contravariant
        self.__infer_variance__ = infer_variance
        self.__default__ = default
        self.__module__ = sys._caller_module()


class TypeVarTuple(_TypeVarLike):
    def __init__(self, name, *, default=None):
        self.__name__ = name
        self.__infer_variance__ = True

    def __iter__(self):
        yield Unpack[self]


class ParamSpec(_TypeVarLike):
    def __init__(self, name, *, bound=None, covariant=False, contravariant=False, default=None):
        self.__name__ = name
        self.__bound__ = bound
        self.__covariant__ = covariant
        self.__contravariant__ = contravariant
        self.__infer_variance__ = False

    @property
    def args(self):
        return ParamSpecArgs(self)

    @property
    def kwargs(self):
        return ParamSpecKwargs(self)


class ParamSpecArgs(_Form):
    def __init__(self, origin):
        self.__origin__ = origin

    def __repr__(self):
        return f"{self.__origin__.__name__}.args"


class ParamSpecKwargs(_Form):
    def __init__(self, origin):
        self.__origin__ = origin

    def __repr__(self):
        return f"{self.__origin__.__name__}.kwargs"


class TypeAliasType(_Form):
    def __init__(self, name, value, *, type_params=()):
        self.__name__ = name
        self._thunk = value
        self.__type_params__ = type_params
        self.__module__ = sys._caller_module()

    @property
    def __value__(self):
        v = self._thunk
        if isinstance(v, types.FunctionType):
            v = v()
            if isinstance(v, dict) and len(v) == 1:
                v = next(iter(v.values()))
        return v

    def __repr__(self):
        return self.__name__

    def __getitem__(self, args):
        return _Alias(self, args)


def _params(args):
    out = []
    for a in args:
        if isinstance(a, _TypeVarLike):
            if a not in out:
                out.append(a)
        elif isinstance(a, (tuple, list)):
            for p in _params(a):
                if p not in out:
                    out.append(p)
        elif isinstance(a, GenericAlias):
            for p in _params(a.__args__):
                if p not in out:
                    out.append(p)
    return tuple(out)


def _replace(t, m):
    if isinstance(t, _TypeVarLike):
        return m.get(t, t)
    if isinstance(t, (tuple, list)):
        return type(t)(_replace(x, m) for x in t)
    if isinstance(t, _UnionAlias):
        return _mk_union([_replace(x, m) for x in t.__args__], t._pipe)
    if isinstance(t, _AnnotatedAlias):
        return _AnnotatedAlias(_replace(t.__origin__, m), t.__metadata__)
    if isinstance(t, _Alias):
        return type(t)(t.__origin__, tuple(_replace(x, m) for x in t.__args__), t._name)
    if isinstance(t, GenericAlias):
        return GenericAlias(t.__origin__, tuple(_replace(x, m) for x in t.__args__))
    return t


def _subst(alias, args):
    ps = alias.__parameters__
    args = _tuplify(args)
    if not ps:
        raise TypeError(f"{alias!r} is not a generic class")
    if len(ps) != len(args) and not any(isinstance(p, (ParamSpec, TypeVarTuple)) for p in ps):
        raise TypeError(f"Too {'many' if len(args) > len(ps) else 'few'} arguments for {alias!r}; actual {len(args)}, expected {len(ps)}")
    return _replace(alias, dict(zip(ps, map(_conv, args))))


def _alias(cls, item):
    return GenericAlias(cls, item)


class Generic:
    __slots__ = ()

    def __class_getitem__(cls, params):
        params = tuple(map(_conv, _tuplify(params)))
        if cls is Generic:
            return _Alias(cls, tuple(p.__args__[0] if isinstance(p, _Alias) and p._name == "Unpack" else p for p in params), "Generic")
        return _Alias(cls, params)

    def __init_subclass__(cls, **kw):
        super().__init_subclass__(**kw)
        ps = []
        for b in cls.__dict__.get("__orig_bases__", ()):
            if isinstance(b, GenericAlias):
                if b.__origin__ is Generic or b.__origin__ is Protocol:
                    ps = list(b.__args__)
                    break
                for p in b.__parameters__:
                    if p not in ps:
                        ps.append(p)
        cls.__parameters__ = tuple(ps)
        if ps and "__type_params__" not in cls.__dict__:
            cls.__type_params__ = tuple(ps)


_PROTO_SKIP = {"__abstractmethods__", "__annotations__", "__annotate__", "__dict__", "__doc__", "__init__", "__module__",
               "__new__", "__slots__", "__subclasshook__", "__weakref__", "__class_getitem__", "__match_args__", "__static_attributes__",
               "__qualname__", "__orig_bases__", "__parameters__", "__type_params__", "_is_protocol", "_is_runtime_protocol", "_abc_registry",
               "__protocol_attrs__", "__hash__", "__init_subclass__", "__firstlineno__"}


def _proto_attrs(cls):
    out = set()
    for b in cls.__mro__[:-1]:
        if b.__name__ in ("Protocol", "Generic"):
            continue
        for n in list(b.__dict__) + list(getattr(b, "__annotations__", ())):
            if n not in _PROTO_SKIP:
                out.add(n)
    return out


class _ProtocolMeta(ABCMeta):
    def __instancecheck__(cls, obj):
        if not cls.__dict__.get("_is_protocol", False):
            return super().__instancecheck__(obj)
        if not cls.__dict__.get("_is_runtime_protocol", False):
            raise TypeError("Instance and class checks can only be used with @runtime_checkable protocols")
        if super().__instancecheck__(obj):
            return True
        return all(hasattr(obj, a) and getattr(type(obj), a, 0) is not None for a in _proto_attrs(cls))

    def __subclasscheck__(cls, sub):
        if cls.__dict__.get("_is_runtime_protocol", False) and cls.__dict__.get("_is_protocol", False):
            if all(hasattr(sub, a) for a in _proto_attrs(cls)):
                return True
        return super().__subclasscheck__(sub)


class Protocol(Generic, metaclass=_ProtocolMeta):
    __slots__ = ()
    _is_protocol = True

    def __class_getitem__(cls, params):
        if cls is Protocol:
            return _Alias(cls, _tuplify(params), "Protocol")
        return _Alias(cls, tuple(map(_conv, _tuplify(params))))

    def __init_subclass__(cls, **kw):
        super().__init_subclass__(**kw)
        cls._is_protocol = any(b is Protocol for b in cls.__bases__)
        if cls._is_protocol and "__init__" not in cls.__dict__:
            def __init__(self, *a, **k):
                if type(self).__dict__.get("_is_protocol", False):
                    raise TypeError("Protocols cannot be instantiated")
                for b in type(self).__mro__:
                    f = b.__dict__.get("__init__")
                    if f is not None and not getattr(f, "_proto_init", False):
                        return f(self, *a, **k)
            __init__._proto_init = True
            cls.__init__ = __init__


def runtime_checkable(cls):
    cls._is_runtime_protocol = True
    return cls


runtime = runtime_checkable


class _Deprecated(_Alias):
    """`typing.List` and friends: usable bare or subscripted."""

    def __init__(self, origin, name, n=1):
        super().__init__(origin, (), name)

    def __repr__(self):
        return "typing." + self._name

    def __getitem__(self, params):
        params = _tuplify(params)
        if self._name == "Callable":
            a, r = params
            params = (tuple(a) if isinstance(a, (list, tuple)) else (a,)) + (r,)
        return _Alias(self.__origin__, tuple(map(_conv, params)), self._name)

    def __call__(self, *a, **k):
        if self.__origin__ in (list, dict, set, frozenset, tuple, type):
            raise TypeError(f"Type {self._name} cannot be instantiated; use {self.__origin__.__name__}() instead")
        return self.__origin__(*a, **k)

    def __instancecheck__(self, obj):
        return isinstance(obj, self.__origin__)

    def __subclasscheck__(self, cls):
        return issubclass(cls, self.__origin__)


for _n, _o in dict(List=list, Dict=dict, Set=set, FrozenSet=frozenset, Tuple=tuple, Type=type).items():
    globals()[_n] = _Deprecated(_o, _n)
for _n in ("Hashable Iterable Iterator Reversible Generator Awaitable Coroutine AsyncIterable AsyncIterator AsyncGenerator Sized Container "
           "Collection Callable MutableSet Mapping MutableMapping Sequence MutableSequence KeysView ItemsView ValuesView MappingView").split():
    globals()[_n] = _Deprecated(getattr(_abc, _n), _n)
AbstractSet = _Deprecated(_abc.Set, "AbstractSet")
ByteString = _Deprecated(_abc.Sequence, "ByteString")
Text = str


def __getattr__(name):
    if name in ("DefaultDict", "OrderedDict", "Counter", "ChainMap", "Deque"):
        import collections
        o = getattr(collections, {"DefaultDict": "defaultdict", "Deque": "deque"}.get(name, name))
        return _Deprecated(o, name)
    if name in ("Pattern", "Match"):
        import re
        return _Deprecated(getattr(re, name), name)
    raise AttributeError(f"module 'typing' has no attribute '{name}'")


AnyStr = TypeVar("AnyStr", bytes, str)


class IO(Generic[AnyStr]):
    pass


class TextIO(IO[str]):
    pass


class BinaryIO(IO[bytes]):
    pass


def _supports(name, meth):
    @runtime_checkable
    class P(Protocol):
        pass
    P.__name__ = P.__qualname__ = name
    setattr(P, meth, abstractmethod(lambda self, *a: None))
    return P


SupportsInt = _supports("SupportsInt", "__int__")
SupportsFloat = _supports("SupportsFloat", "__float__")
SupportsComplex = _supports("SupportsComplex", "__complex__")
SupportsBytes = _supports("SupportsBytes", "__bytes__")
SupportsIndex = _supports("SupportsIndex", "__index__")
SupportsAbs = _supports("SupportsAbs", "__abs__")
SupportsRound = _supports("SupportsRound", "__round__")


def cast(typ, val):
    return val


def assert_type(val, typ):
    return val


def reveal_type(obj):
    print(f"Runtime type is {type(obj).__name__!r}", file=sys.stderr)
    return obj


def assert_never(arg):
    raise AssertionError(f"Expected code to be unreachable, but got: {arg!r}")


def final(f):
    try:
        f.__final__ = True
    except (AttributeError, TypeError):
        pass
    return f


def override(f):
    try:
        f.__override__ = True
    except (AttributeError, TypeError):
        pass
    return f


def no_type_check(f):
    return f


def overload(f):
    def _overload_dummy(*args, **kwds):
        raise NotImplementedError("You should not call an overloaded function.")
    return _overload_dummy


def get_overloads(f):
    return []


def dataclass_transform(**kw):
    return lambda f: f


class NewType(_Form):
    def __init__(self, name, tp):
        self.__name__ = self.__qualname__ = name
        self.__supertype__ = tp
        self.__module__ = sys._caller_module()

    def __call__(self, x):
        return x

    def __repr__(self):
        return f"{self.__module__}.{self.__qualname__}"


def get_origin(tp):
    if isinstance(tp, _AnnotatedAlias):
        return Annotated
    if isinstance(tp, _UnionAlias):
        return types.UnionType if tp._pipe else Union
    if isinstance(tp, (GenericAlias, ParamSpecArgs, ParamSpecKwargs)):
        return tp.__origin__
    if tp is Generic:
        return Generic
    return None


def get_args(tp):
    if isinstance(tp, _AnnotatedAlias):
        return (tp.__origin__,) + tp.__metadata__
    if isinstance(tp, _Deprecated):
        return ()
    if isinstance(tp, GenericAlias):
        a = tp.__args__
        if tp.__origin__ is _abc.Callable and len(a) and a[0] is not ...:
            return (list(a[:-1]), a[-1])
        return a
    return ()


def _eval_type(t, g, l):
    if isinstance(t, ForwardRef):
        t = t.__forward_arg__
    if isinstance(t, str):
        t = eval(t, g, l)
        return _eval_type(_conv(t), g, l)
    if isinstance(t, _UnionAlias):
        return _mk_union([_eval_type(a, g, l) for a in t.__args__], t._pipe)
    if isinstance(t, _AnnotatedAlias):
        return _AnnotatedAlias(_eval_type(t.__origin__, g, l), t.__metadata__)
    if isinstance(t, _Alias) and not isinstance(t, _Deprecated) and t._name != "Literal":
        return type(t)(t.__origin__, tuple(_eval_type(a, g, l) for a in t.__args__), t._name)
    if type(t) is GenericAlias:
        return GenericAlias(t.__origin__, tuple(_eval_type(_conv(a) if isinstance(a, str) else a, g, l) for a in t.__args__))
    return t


def _strip_annotated(t):
    if isinstance(t, _AnnotatedAlias):
        return _strip_annotated(t.__origin__)
    if isinstance(t, _UnionAlias):
        return _mk_union([_strip_annotated(a) for a in t.__args__], t._pipe)
    if isinstance(t, _Alias) and not isinstance(t, _Deprecated) and t._name != "Literal":
        return type(t)(t.__origin__, tuple(_strip_annotated(a) for a in t.__args__), t._name)
    if type(t) is GenericAlias:
        return GenericAlias(t.__origin__, tuple(_strip_annotated(a) for a in t.__args__))
    return t


def get_type_hints(obj, globalns=None, localns=None, include_extras=False):
    hints = {}
    if isinstance(obj, type):
        for base in reversed(obj.__mro__):
            ann = base.__dict__.get("__annotations__") if "__annotations__" in base.__dict__ else (
                base.__annotations__ if "__annotate__" in base.__dict__ else {})
            g = globalns if globalns is not None else getattr(sys.modules.get(base.__module__), "__dict__", {})
            l = localns if localns is not None else {**vars(base), base.__name__: base}
            for n, t in ann.items():
                hints[n] = _eval_type(_conv(t), g, l)
    else:
        while hasattr(obj, "__wrapped__"):
            obj = obj.__wrapped__
        g = globalns if globalns is not None else getattr(obj, "__globals__", getattr(obj, "__dict__", {}))
        for n, t in getattr(obj, "__annotations__", {}).items():
            hints[n] = _eval_type(_conv(t), g, localns)
    return hints if include_extras else {n: _strip_annotated(t) for n, t in hints.items()}


def is_typeddict(tp):
    return isinstance(tp, _TypedDictMeta)


def is_protocol(tp):
    return isinstance(tp, type) and getattr(tp, "_is_protocol", False) and tp is not Protocol


class _TypedDictMeta(type):
    def __new__(mcls, name, bases, ns, total=True):
        ns = dict(ns)
        own = ns.pop("__annotate__", None)
        cls = type.__new__(_TypedDictMeta, name, (dict,), ns)
        ann = {}
        req, optional = set(), set()
        for b in bases:
            if isinstance(b, _TypedDictMeta) and b is not TypedDict:
                ann.update(b.__annotations__)
                req |= b.__required_keys__
                optional |= b.__optional_keys__
        new = own() if own else dict(ns.get("__annotations__", {}))
        for k, t in new.items():
            o = get_origin(t)
            is_req = total
            if o is Required:
                is_req = True
            elif o is NotRequired:
                is_req = False
            (req if is_req else optional).add(k)
        ann.update(new)
        cls.__annotations__ = ann
        cls.__required_keys__ = frozenset(req)
        cls.__optional_keys__ = frozenset(optional)
        cls.__total__ = total
        return cls

    def __call__(cls, *a, **k):
        if cls is TypedDict:
            name, fields = a
            return _TypedDictMeta(name, (), {"__annotations__": dict(fields), "__module__": sys._caller_module()}, **k)
        return dict(*a, **k)

    def __instancecheck__(cls, obj):
        raise TypeError("TypedDict does not support instance and class checks")


class TypedDict(dict, metaclass=_TypedDictMeta):
    pass


class _NamedTupleMeta(type):
    def __new__(mcls, name, bases, ns):
        if ns.get("_root"):
            return type.__new__(mcls, name, bases, ns)
        import collections
        ann = ns["__annotate__"]() if "__annotate__" in ns else dict(ns.get("__annotations__", {}))
        defaults = []
        for n in ann:
            if n in ns:
                defaults.append(ns[n])
            elif defaults:
                raise TypeError(f"Non-default namedtuple field {n} cannot follow default field{'s' if len(defaults) > 1 else ''} "
                                + ", ".join(k for k in ann if k in ns))
        nt = collections.namedtuple(name, list(ann), defaults=defaults, module=ns.get("__module__"))
        nt.__annotations__ = ann
        extra = tuple(b for b in bases if b is not NamedTuple)
        if extra:
            nt = type(name, (nt,) + extra, {"__slots__": (), "__annotations__": ann, "__module__": ns.get("__module__")})
        for k, v in ns.items():
            if k not in ann and k not in ("__annotate__", "__annotations__", "__module__", "__orig_bases__"):
                setattr(nt, k, v)
                if hasattr(type(v), "__set_name__"):
                    type(v).__set_name__(v, nt, k)
        return nt

    def __call__(cls, typename, fields=(), **kw):
        import collections
        fields = list(fields) or list(kw.items())
        nt = collections.namedtuple(typename, [n for n, _ in fields], module=sys._caller_module())
        nt.__annotations__ = dict(fields)
        return nt


class NamedTuple(metaclass=_NamedTupleMeta):
    _root = True


__all__ = [n for n in list(globals()) if n[0] != "_" and n not in ("sys", "types", "abstractmethod", "ABCMeta", "GenericAlias")] + [
    "DefaultDict", "OrderedDict", "Counter", "ChainMap", "Deque", "Pattern", "Match"]
