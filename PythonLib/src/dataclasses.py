"""Data classes."""
import sys
import types
from types import GenericAlias as _GA


class FrozenInstanceError(AttributeError):
    pass


class _Missing:
    def __repr__(self):
        return "<dataclasses._MISSING_TYPE object>"


MISSING = _Missing()


class KW_ONLY:
    pass


class _FieldKind:
    def __init__(self, name):
        self.name = name

    def __repr__(self):
        return self.name


_FIELD = _FieldKind("_FIELD")
_FIELD_CLASSVAR = _FieldKind("_FIELD_CLASSVAR")
_FIELD_INITVAR = _FieldKind("_FIELD_INITVAR")


class InitVar:
    __is_type_form__ = True

    def __init__(self, type):
        self.type = type

    def __repr__(self):
        import typing
        return f"dataclasses.InitVar[{typing._type_repr(self.type)}]"

    def __class_getitem__(cls, t):
        return InitVar(t)


class Field:
    def __init__(self, default, default_factory, init, repr, hash, compare, metadata, kw_only):
        self.name = self.type = None
        self.default = default
        self.default_factory = default_factory
        self.init = init
        self.repr = repr
        self.hash = hash
        self.compare = compare
        self.metadata = types.MappingProxyType(metadata or {})
        self.kw_only = kw_only
        self._field_type = None

    def __repr__(self):
        return (f"Field(name={self.name!r},type={self.type!r},default={self.default!r},default_factory={self.default_factory!r},init={self.init!r},"
                f"repr={self.repr!r},hash={self.hash!r},compare={self.compare!r},metadata={self.metadata!r},kw_only={self.kw_only!r},_field_type={self._field_type!r})")
    __class_getitem__ = classmethod(_GA)


def field(*, default=MISSING, default_factory=MISSING, init=True, repr=True, hash=None, compare=True, metadata=None, kw_only=MISSING):
    if default is not MISSING and default_factory is not MISSING:
        raise ValueError("cannot specify both default and default_factory")
    return Field(default, default_factory, init, repr, hash, compare, metadata, kw_only)


def _kind(t):
    """Whether annotation `t` marks a ClassVar or InitVar; handles string annotations."""
    if isinstance(t, str):
        head = t.split("[")[0].strip().split(".")[-1]
        if head == "ClassVar":
            return _FIELD_CLASSVAR
        if head == "InitVar":
            return _FIELD_INITVAR
        return _FIELD
    if isinstance(t, InitVar) or t is InitVar:
        return _FIELD_INITVAR
    if getattr(t, "_name", None) == "ClassVar" and type(t).__module__ == "typing":
        return _FIELD_CLASSVAR
    return _FIELD


def _is_kw_only(t):
    return t is KW_ONLY or (isinstance(t, str) and t.split(".")[-1] == "KW_ONLY")


class _Factory:
    def __repr__(self):
        return "<factory>"


_FACTORY = _Factory()


def _make_init(cls, fields, frozen, post, slots):
    inits = [f for f in fields if f._field_type in (_FIELD, _FIELD_INITVAR)]
    std = [f for f in inits if f.init and not f.kw_only]
    kwo = [f for f in inits if f.init and f.kw_only]
    seen = None
    for f in std:
        if f.default is not MISSING or f.default_factory is not MISSING:
            seen = f.name
        elif seen is not None:
            raise TypeError(f"non-default argument {f.name!r} follows default argument {seen!r}")
    env = {"_F": _FACTORY, "_set": object.__setattr__}

    def param(i, f):
        if f.default is not MISSING:
            env[f"_d{i}"] = f.default
            return f"{f.name}=_d{i}"
        if f.default_factory is not MISSING:
            return f"{f.name}=_F"
        return f.name
    me = "self" if all(f.name != "self" for f in inits) else "__dataclass_self__"
    idx = {id(f): i for i, f in enumerate(inits)}
    params = [me] + [param(idx[id(f)], f) for f in std]
    if kwo:
        params += ["*"] + [param(idx[id(f)], f) for f in kwo]
    body = []
    for f in inits:
        i = idx[id(f)]
        if f._field_type is _FIELD_INITVAR:
            continue
        if f.default_factory is not MISSING:
            env[f"_f{i}"] = f.default_factory
            v = f"_f{i}() if {f.name} is _F else {f.name}" if f.init else f"_f{i}()"
        elif f.init:
            v = f.name
        elif f.default is not MISSING and slots:
            env[f"_d{i}"] = f.default
            v = f"_d{i}"
        else:
            continue
        body.append(f" _set({me}, {f.name!r}, {v})" if frozen else f" {me}.{f.name} = {v}")
    if post:
        body.append(f" {me}.__post_init__({', '.join(f.name for f in inits if f._field_type is _FIELD_INITVAR)})")
    src = f"def __init__({', '.join(params)}):\n" + ("\n".join(body) or " pass") + "\n"
    exec(src, env)
    fn = env["__init__"]
    fn.__qualname__ = f"{cls.__qualname__}.__init__"
    fn.__annotations__ = {**{f.name: f.type for f in std + kwo}, "return": None}
    return fn


def _recursive_repr(cls, names):
    running = set()

    def __repr__(self):
        k = id(self)
        if k in running:
            return "..."
        running.add(k)
        try:
            return self.__class__.__qualname__ + "(" + ", ".join([f"{n}={getattr(self, n)!r}" for n in names]) + ")"
        finally:
            running.discard(k)
    __repr__.__wrapped__ = __repr__
    return __repr__


def _tuple_of(names):
    def get(o):
        return tuple([getattr(o, n) for n in names])
    return get


def _frozen_setattr(cls, names):
    def __setattr__(self, name, value):
        if type(self) is cls or name in names:
            raise FrozenInstanceError(f"cannot assign to field {name!r}")
        super(cls, self).__setattr__(name, value)

    def __delattr__(self, name):
        if type(self) is cls or name in names:
            raise FrozenInstanceError(f"cannot delete field {name!r}")
        super(cls, self).__delattr__(name)
    return __setattr__, __delattr__


def _process(cls, init, repr, eq, order, unsafe_hash, frozen, match_args, kw_only, slots, weakref_slot):
    fields = {}
    any_frozen = has_bases = False
    for b in cls.__mro__[-1:0:-1]:
        bf = b.__dict__.get("__dataclass_fields__")
        if bf is not None:
            has_bases = True
            for f in bf.values():
                fields[f.name] = f
            if b.__dict__["__dataclass_params__"].frozen:
                any_frozen = True
            elif frozen:
                raise TypeError("cannot inherit frozen dataclass from a non-frozen one")
    if has_bases and any_frozen and not frozen:
        raise TypeError("cannot inherit non-frozen dataclass from a frozen one")
    ann = cls.__annotations__ if "__annotate__" in cls.__dict__ or "__annotations__" in cls.__dict__ else {}
    kwo = kw_only
    for name, tp in ann.items():
        if _is_kw_only(tp):
            kwo = True
            continue
        d = cls.__dict__.get(name, MISSING)
        if isinstance(d, types.MemberDescriptorType):
            d = MISSING
        f = d if isinstance(d, Field) else field(default=d)
        f.name = name
        f.type = tp
        f._field_type = _kind(tp)
        if f._field_type is _FIELD_CLASSVAR:
            if f.default_factory is not MISSING:
                raise TypeError(f"field {name} cannot have a default factory")
        else:
            if f.kw_only is MISSING:
                f.kw_only = kwo
            if f.default.__class__.__hash__ is None:
                raise ValueError(f"mutable default {type(f.default)} for field {name} is not allowed: use default_factory")
        fields[name] = f
        if isinstance(d, Field):
            if d.default is MISSING:
                delattr(cls, name)
            else:
                setattr(cls, name, d.default)
    for name, v in list(cls.__dict__.items()):
        if isinstance(v, Field) and name not in ann:
            raise TypeError(f"{name!r} is a field but has no type annotation")
    cls.__dataclass_fields__ = fields
    params = types.SimpleNamespace(init=init, repr=repr, eq=eq, order=order, unsafe_hash=unsafe_hash, frozen=frozen, match_args=match_args,
                                   kw_only=kw_only, slots=slots, weakref_slot=weakref_slot)
    cls.__dataclass_params__ = params
    flds = [f for f in fields.values() if f._field_type is _FIELD]
    own = cls.__dict__
    explicit_hash = not ("__hash__" not in own or (own["__hash__"] is None and "__eq__" in own))

    def put(name, fn):
        fn.__name__ = name
        fn.__qualname__ = f"{cls.__qualname__}.{name}"
        setattr(cls, name, fn)
    has_post = hasattr(cls, "__post_init__")
    if init:
        cls.__init__ = _make_init(cls, list(fields.values()), frozen, has_post, slots)
    if repr and "__repr__" not in own:
        put("__repr__", _recursive_repr(cls, [f.name for f in flds if f.repr]))
    cmp = _tuple_of([f.name for f in flds if f.compare])
    if eq and "__eq__" not in own:
        def __eq__(self, other):
            if self is other:
                return True
            if other.__class__ is self.__class__:
                return cmp(self) == cmp(other)
            return NotImplemented
        put("__eq__", __eq__)
    if order:
        if not eq:
            raise ValueError("eq must be true if order is true")
        for n, op in (("__lt__", lambda a, b: a < b), ("__le__", lambda a, b: a <= b), ("__gt__", lambda a, b: a > b), ("__ge__", lambda a, b: a >= b)):
            if n in own:
                raise TypeError(f"Cannot overwrite attribute {n} in class {cls.__name__}. Consider using functools.total_ordering")

            def method(self, other, op=op):
                if other.__class__ is self.__class__:
                    return op(cmp(self), cmp(other))
                return NotImplemented
            put(n, method)
    if frozen:
        for n in ("__setattr__", "__delattr__"):
            if n in own:
                raise TypeError(f"Cannot overwrite attribute {n} in class {cls.__name__}")
        a, b = _frozen_setattr(cls, {f.name for f in flds})
        put("__setattr__", a)
        put("__delattr__", b)
    if unsafe_hash and explicit_hash:
        raise TypeError(f"Cannot overwrite attribute __hash__ in class {cls.__name__}")
    if unsafe_hash or (eq and frozen and not explicit_hash):
        key = _tuple_of([f.name for f in flds if (f.compare if f.hash is None else f.hash)])
        put("__hash__", lambda self: hash(key(self)))
    elif eq and not explicit_hash:
        cls.__hash__ = None
    if match_args and "__match_args__" not in own:
        cls.__match_args__ = tuple(f.name for f in fields.values() if f.init and not f.kw_only and f._field_type is not _FIELD_CLASSVAR)
    if slots:
        cls = _add_slots(cls, [f.name for f in flds], frozen)
    if "__abstractmethods__" in cls.__dict__:
        import abc
        abc.update_abstractmethods(cls)
    return cls


def _add_slots(cls, names, frozen):
    if "__slots__" in cls.__dict__:
        raise TypeError(f"{cls.__name__} already specifies __slots__")
    ns = dict(cls.__dict__)
    inherited = {s for b in cls.__mro__[1:-1] for s in ([b.__dict__["__slots__"]] if isinstance(b.__dict__.get("__slots__"), str) else b.__dict__.get("__slots__", ()))}
    ns["__slots__"] = tuple(n for n in names if n not in inherited)
    for n in names:
        ns.pop(n, None)
    ns.pop("__dict__", None)
    new = type(cls)(cls.__name__, cls.__bases__, ns)
    new.__qualname__ = cls.__qualname__
    # closures over `__class__` and over the frozen setters must see the new class
    from _tools import rebind_class
    rebind_class(cls, new)
    if frozen:
        a, b = _frozen_setattr(new, set(names))
        for n, f in (("__setattr__", a), ("__delattr__", b)):
            f.__name__ = n
            setattr(new, n, f)
    return new


def dataclass(cls=None, /, *, init=True, repr=True, eq=True, order=False, unsafe_hash=False, frozen=False, match_args=True, kw_only=False,
              slots=False, weakref_slot=False):
    def wrap(c):
        return _process(c, init, repr, eq, order, unsafe_hash, frozen, match_args, kw_only, slots, weakref_slot)
    return wrap if cls is None else wrap(cls)


def is_dataclass(obj):
    return hasattr(obj if isinstance(obj, type) else type(obj), "__dataclass_fields__")


def fields(obj):
    try:
        fs = obj.__dataclass_fields__
    except AttributeError:
        raise TypeError("must be called with a dataclass type or instance") from None
    return tuple(f for f in fs.values() if f._field_type is _FIELD)


def _conv(o, factory):
    if is_dataclass(o) and not isinstance(o, type):
        return factory([(f.name, _conv(getattr(o, f.name), factory)) for f in fields(o)])
    if isinstance(o, tuple) and hasattr(o, "_fields"):
        return type(o)(*[_conv(v, factory) for v in o])
    if isinstance(o, (list, tuple)):
        return type(o)(_conv(v, factory) for v in o)
    if isinstance(o, dict):
        if hasattr(type(o), "default_factory") or type(o).__name__ == "defaultdict":
            r = type(o)(o.default_factory)
            for k, v in o.items():
                r[_conv(k, factory)] = _conv(v, factory)
            return r
        return type(o)((_conv(k, factory), _conv(v, factory)) for k, v in o.items())
    import copy
    return copy.deepcopy(o)


def asdict(obj, *, dict_factory=dict):
    if not is_dataclass(obj) or isinstance(obj, type):
        raise TypeError("asdict() should be called on dataclass instances")
    return _conv(obj, dict_factory)


def astuple(obj, *, tuple_factory=tuple):
    if not is_dataclass(obj) or isinstance(obj, type):
        raise TypeError("astuple() should be called on dataclass instances")
    return _conv(obj, lambda kv: tuple_factory([v for _, v in kv]))


def replace(obj, /, **changes):
    if not is_dataclass(obj) or isinstance(obj, type):
        raise TypeError("replace() should be called on dataclass instances")
    for f in obj.__dataclass_fields__.values():
        if f._field_type is _FIELD_CLASSVAR:
            continue
        if not f.init:
            if f.name in changes:
                raise TypeError(f"field {f.name} is declared with init=False, it cannot be specified with replace()")
            continue
        if f.name not in changes:
            if f._field_type is _FIELD_INITVAR and f.default is MISSING:
                raise TypeError(f"InitVar {f.name!r} must be specified with replace()")
            changes[f.name] = getattr(obj, f.name)
    return obj.__class__(**changes)


def make_dataclass(cls_name, fields, *, bases=(), namespace=None, module=None, **kw):
    ns = dict(namespace or {})
    ann = {}
    for item in fields:
        if isinstance(item, str):
            ann[item] = "typing.Any"
        else:
            ann[item[0]] = item[1]
            if len(item) == 3:
                ns[item[0]] = item[2]
    ns["__annotations__"] = ann
    ns["__module__"] = module or sys._caller_module()
    cls = types.new_class(cls_name, bases, {}, lambda d: d.update(ns))
    return dataclass(cls, **kw)
