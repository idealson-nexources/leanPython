"""Data validation using type hints."""
import collections.abc as _abc
import enum as _enum
import functools as _ft
import json as _json
import sys as _sys
import types as _types
import typing as _t
from abc import ABCMeta as _ABCMeta
import pydantic_core as _core
from pydantic_core import (ValidationError, PydanticUndefined, PydanticCustomError, PydanticKnownError, PydanticOmit, PydanticUseDefault,
                           core_schema, Invalid, State, SerState, ValidationInfo)
from pydantic_core.core_schema import CoreSchema, SerializationInfo, FieldSerializationInfo, SerializerFunctionWrapHandler, ValidatorFunctionWrapHandler

VERSION = __version__ = "2.10.0"


class PydanticUserError(TypeError):
    def __init__(self, message, *, code=None):
        super().__init__(message)
        self.message, self.code = message, code


class PydanticUndefinedAnnotation(NameError):
    pass


class PydanticSchemaGenerationError(PydanticUserError):
    pass


class PydanticInvalidForJsonSchema(PydanticUserError):
    pass


class PydanticDeprecatedSince20(DeprecationWarning):
    pass


class ConfigDict(dict):
    def __new__(cls, *a, **k):
        return dict(*a, **k)


GetCoreSchemaHandler = GetJsonSchemaHandler = _t.Any


# ---------------------------------------------------------------- fields
_CONSTRAINTS = ("gt", "ge", "lt", "le", "multiple_of", "min_length", "max_length", "pattern", "strict", "allow_inf_nan", "strip_whitespace", "to_lower",
                "to_upper", "max_digits", "decimal_places")


class FieldInfo:
    def __init__(self, *, default=PydanticUndefined, default_factory=None, annotation=None, **kw):
        self.default = PydanticUndefined if default is ... else default
        self.default_factory = default_factory
        self.annotation = annotation
        if self.default is not PydanticUndefined and default_factory is not None:
            raise TypeError("cannot specify both default and default_factory")
        self.alias = kw.pop("alias", None)
        self.validation_alias = kw.pop("validation_alias", None) or self.alias
        self.serialization_alias = kw.pop("serialization_alias", None) or self.alias
        for n in ("title", "description", "examples", "exclude", "discriminator", "deprecated", "json_schema_extra", "frozen", "validate_default", "init",
                  "init_var", "kw_only", "union_mode", "coerce_numbers_to_str", "field_title_generator", "fail_fast"):
            setattr(self, n, kw.pop(n, None))
        self.repr = kw.pop("repr", True)
        self._constraints = {k: kw.pop(k) for k in _CONSTRAINTS if kw.get(k) is not None}
        self.metadata = []

    def is_required(self):
        return self.default is PydanticUndefined and self.default_factory is None

    def get_default(self, *, call_default_factory=False, validated_data=None):
        if self.default_factory is not None:
            return self._make(validated_data) if call_default_factory else None
        d = self.default
        if type(d) in (int, str, float, bool, bytes, tuple, type(None), type):
            return d
        import copy
        return copy.deepcopy(d) if type(d) in (list, dict, set) else copy.copy(d) if isinstance(d, (list, dict, set)) else d

    def _make(self, data):
        f = self.default_factory
        if isinstance(f, _types.FunctionType) and f.__code__.co_argcount - len(f.__defaults__ or ()) == 1:
            return f(data)
        return f()

    @classmethod
    def from_annotation(cls, annotation):
        return _field_from(annotation, PydanticUndefined)

    def __repr__(self):
        a = [f"annotation={_t._type_repr(self.annotation) if self.annotation is not None else 'NoneType'}", f"required={self.is_required()}"]
        if self.default is not PydanticUndefined:
            a.append(f"default={self.default!r}")
        if self.default_factory is not None:
            a.append(f"default_factory={getattr(self.default_factory, '__name__', self.default_factory)}")
        for n in ("alias", "title", "description", "frozen"):
            if getattr(self, n) is not None:
                a.append(f"{n}={getattr(self, n)!r}")
        return f"FieldInfo({', '.join(a)})"


def Field(default=PydanticUndefined, *, default_factory=None, regex=None, **kw):
    return FieldInfo(default=default, default_factory=default_factory, **kw)


class ModelPrivateAttr:
    def __init__(self, default=PydanticUndefined, *, default_factory=None):
        self.default, self.default_factory = default, default_factory

    def get_default(self):
        import copy
        return self.default_factory() if self.default_factory is not None else copy.deepcopy(self.default)


def PrivateAttr(default=PydanticUndefined, *, default_factory=None, init=False):
    return ModelPrivateAttr(default, default_factory=default_factory)


def _field_from(ann, default):
    """FieldInfo for an annotation, merging `Field(...)` found in `Annotated` and in the default."""
    info = FieldInfo(annotation=ann)
    metas = []
    if isinstance(ann, _t._AnnotatedAlias):
        for m in ann.__metadata__:
            if isinstance(m, FieldInfo):
                metas.append(m)
    if isinstance(default, FieldInfo):
        metas.append(default)
    elif default is not PydanticUndefined:
        info.default = default
    for m in metas:
        for k, v in m.__dict__.items():
            if k in ("annotation", "metadata"):
                continue
            if k == "_constraints":
                info._constraints = {**info._constraints, **v}
            elif (v is not None or k == "default") and v is not PydanticUndefined and not (k == "repr" and v is True):
                setattr(info, k, v)
    return info


# ---------------------------------------------------------------- decorators
class _Deco:
    """Decorated validator or serialiser; behaves as the wrapped method."""

    def __init__(self, kind, wrapped, **info):
        self.kind, self.wrapped, self.info = kind, wrapped, info

    def __get__(self, obj, cls=None):
        w = self.wrapped
        if isinstance(w, classmethod):
            return _types.MethodType(w.__func__, cls)
        if isinstance(w, staticmethod):
            return w.__func__
        return w if obj is None else _types.MethodType(w, obj)

    def __getattr__(self, n):
        if n in ("__name__", "__doc__", "__qualname__", "__wrapped__"):
            return getattr(self.wrapped, n)
        raise AttributeError(n)

    __isabstractmethod__ = False


def _fn(f):
    return f.__func__ if isinstance(f, (classmethod, staticmethod)) else f


def _nargs(f):
    """Positional parameters accepted by a callable without its bound receiver."""
    if isinstance(f, (staticmethod, classmethod)):
        n = _fn(f).__code__.co_argcount
        return n - 1 if isinstance(f, classmethod) else n
    if isinstance(f, _types.MethodType):
        return _nargs(f.__func__) - 1
    if isinstance(f, _types.FunctionType):
        return f.__code__.co_argcount - len(f.__defaults__ or ())
    if isinstance(f, _ft.partial):
        return _nargs(f.func) - len(f.args)
    return 1


def field_validator(field, /, *fields, mode="after", check_fields=None, json_schema_input_type=None):
    if not isinstance(field, str):
        raise PydanticUserError("`@field_validator` should be used with fields and keyword arguments, not bare. E.g. usage should be `@validator('<field_name>', ...)`")

    def dec(f):
        if not isinstance(f, (classmethod, staticmethod)):
            f = classmethod(f)
        return _Deco("fv", f, fields=(field,) + fields, mode=mode, check=check_fields is not False)
    return dec


def model_validator(*, mode):
    def dec(f):
        if mode != "after" and not isinstance(f, (classmethod, staticmethod)):
            f = classmethod(f)
        return _Deco("mv", f, mode=mode)
    return dec


def field_serializer(*fields, mode="plain", return_type=PydanticUndefined, when_used="always", check_fields=None):
    return lambda f: _Deco("fs", f, fields=fields, mode=mode, when=when_used)


def model_serializer(f=None, /, *, mode="plain", when_used="always", return_type=PydanticUndefined):
    dec = lambda f: _Deco("ms", f, mode=mode, when=when_used)
    return dec(f) if f is not None else dec


class _Computed:
    def __init__(self, prop, alias=None, repr=True):
        self.prop, self.alias, self.repr = prop, alias, repr

    def __set_name__(self, owner, name):
        self.name = name
        if hasattr(self.prop, "__set_name__"):
            self.prop.__set_name__(owner, name)

    def __get__(self, obj, cls=None):
        return self if obj is None else self.prop.__get__(obj, cls)


def computed_field(f=None, /, *, alias=None, repr=True, **kw):
    dec = lambda f: _Computed(f if isinstance(f, (property, _ft.cached_property)) else property(f), alias, repr)
    return dec(f) if f is not None else dec


class _FnMarker:
    def __init__(self, func):
        self.func = func


class BeforeValidator(_FnMarker):
    pass


class AfterValidator(_FnMarker):
    pass


class PlainValidator(_FnMarker):
    pass


class WrapValidator(_FnMarker):
    pass


class PlainSerializer:
    def __init__(self, func, return_type=PydanticUndefined, when_used="always"):
        self.func, self.when_used = func, when_used


class WrapSerializer(PlainSerializer):
    pass


class SkipValidation:
    def __class_getitem__(cls, t):
        return _t.Annotated[t, cls()]


class InstanceOf:
    def __class_getitem__(cls, t):
        return _t.Annotated[t, cls()]


class Strict:
    def __init__(self, strict=True):
        self.strict = strict


class StringConstraints:
    def __init__(self, **kw):
        self.kw = {k: v for k, v in kw.items() if v is not None}


class Discriminator:
    def __init__(self, discriminator, **kw):
        self.discriminator = discriminator


class Tag:
    def __init__(self, tag):
        self.tag = tag


class WithJsonSchema:
    def __init__(self, schema, mode=None):
        self.schema = schema


# ---------------------------------------------------------------- schema generation
_SIMPLE = {int: "int", str: "str", bool: "bool", float: "float", bytes: "bytes", type(None): "none", object: "any"}
_NAMED = {"datetime.datetime": "datetime", "datetime.date": "date", "datetime.time": "time", "datetime.timedelta": "timedelta", "decimal.Decimal": "decimal"}


def _constrain(s, c):
    """Apply constraints to the innermost schema that understands them."""
    if s["type"] in ("nullable", "default"):
        return {**s, "schema": _constrain(s["schema"], c)}
    if s["type"] in ("int", "float", "str", "bytes", "decimal", "list", "set", "frozenset", "tuple", "dict", "sequence", "date", "datetime", "time",
                     "timedelta", "bool", "enum"):
        return {**s, **c}
    checks = []
    if any(k in c for k in ("gt", "ge", "lt", "le", "multiple_of")):
        ks = _core._num_checks(c)
        checks.append(lambda v: _core._check(v, ks, v))
    if "min_length" in c or "max_length" in c:
        def length(v):
            _core._len_check(c, "Value", v, len(v))
            return v
        checks.append(length)
    if "strict" in c and not checks:
        return s
    for f in checks:
        s = core_schema.no_info_after_validator_function(f, s)
    return s


def _apply_meta(s, m):
    if isinstance(m, FieldInfo):
        return _constrain(s, m._constraints) if m._constraints else s
    if isinstance(m, BeforeValidator):
        return core_schema._mk("function-before", function=m.func, schema=s, info=_nargs(m.func) > 1)
    if isinstance(m, AfterValidator):
        return core_schema._mk("function-after", function=m.func, schema=s, info=_nargs(m.func) > 1)
    if isinstance(m, PlainValidator):
        return core_schema._mk("function-plain", function=m.func, info=_nargs(m.func) > 1)
    if isinstance(m, WrapValidator):
        return core_schema._mk("function-wrap", function=m.func, schema=s, info=_nargs(m.func) > 2)
    if isinstance(m, PlainSerializer):
        w = isinstance(m, WrapSerializer)
        return {**s, "serialization": {"type": "function-wrap" if w else "function-plain", "function": m.func, "when_used": m.when_used,
                                       "info": _nargs(m.func) > 1 + w}}
    if isinstance(m, Strict):
        return _constrain(s, {"strict": m.strict})
    if isinstance(m, StringConstraints):
        return _constrain(s, m.kw)
    if isinstance(m, SkipValidation):
        return {"type": "any"}
    c = {k: getattr(m, k) for k in _CONSTRAINTS if getattr(m, k, None) is not None and not callable(getattr(m, k))}
    return _constrain(s, c) if c and not isinstance(m, (str, bytes)) else s


class _Handler:
    """Second argument of `__get_pydantic_core_schema__`."""

    def __init__(self, cfg, ns, inner=None, own=None):
        self._cfg, self._ns, self._inner, self._own = cfg, ns, inner, own
        self.field_name = None

    def __call__(self, source):
        return self._inner(source) if self._inner else _gen(source, self._cfg, self._ns, skip=self._own)

    def generate_schema(self, source):
        return _gen(source, self._cfg, self._ns)

    def resolve_ref_schema(self, s):
        return s


def _discriminated(s, d):
    if s["type"] == "nullable":
        return {**s, "schema": _discriminated(s["schema"], d)}
    if callable(d) and not isinstance(d, str):
        return core_schema.tagged_union_schema({c[1]: c[0] for c in s["choices"]}, d)
    ch = {}
    for c in s["choices"]:
        c = c[0] if isinstance(c, tuple) else c
        for v in _t.get_args(c["cls"].model_fields[d].annotation):
            ch[getattr(v, "value", v) if False else v] = c
    return core_schema.tagged_union_schema(ch, d)


def _gen(t, cfg, ns, skip=None):
    """Core schema for a type annotation."""
    if t in _SIMPLE if isinstance(t, type) else False:
        return {"type": _SIMPLE[t]}
    if t is _t.Any:
        return {"type": "any"}
    if t is None:
        return {"type": "none"}
    if isinstance(t, (str, _t.ForwardRef)):
        return _gen(_eval_ann(t, ns.get("g", {}), ns.get("l", {})), cfg, ns)
    if isinstance(t, _t._AnnotatedAlias):
        base = t.__origin__
        fn = lambda src: _gen(src, cfg, ns)
        for m in t.__metadata__:
            if isinstance(m, Discriminator) or (isinstance(m, FieldInfo) and m.discriminator):
                d = m.discriminator
                fn = (lambda f, d: lambda src: _discriminated(f(src), d.discriminator if isinstance(d, Discriminator) else d))(fn, d)
            elif isinstance(m, InstanceOf):
                fn = lambda src: {"type": "is-instance", "cls": base}
            elif hasattr(m, "__get_pydantic_core_schema__"):
                fn = (lambda f, m: lambda src: m.__get_pydantic_core_schema__(src, _Handler(cfg, ns, f)))(fn, m)
            else:
                fn = (lambda f, m: lambda src: _apply_meta(f(src), m))(fn, m)
        return fn(base)
    if isinstance(t, (_t._UnionGenericAlias, _types.UnionType)):
        args = t.__args__
        rest = [a for a in args if a is not type(None)]
        if len(rest) == 1:
            s = _gen(rest[0], cfg, ns)
        else:
            ch = []
            for a in rest:
                tag = next((m.tag for m in getattr(a, "__metadata__", ()) if isinstance(m, Tag)), None)
                g = _gen(a, cfg, ns)
                ch.append((g, tag) if tag is not None else g)
            s = {"type": "union", "choices": ch}
        return {"type": "nullable", "schema": s} if len(rest) < len(args) else s
    if isinstance(t, _t.TypeAliasType):
        return _gen(t.__value__, cfg, ns)
    if isinstance(t, _t.TypeVar):
        return _gen(t.__bound__, cfg, ns) if t.__bound__ is not None else _gen(_t.Union[t.__constraints__], cfg, ns) if t.__constraints__ else {"type": "any"}
    if isinstance(t, _t.NewType):
        return _gen(t.__supertype__, cfg, ns)
    if isinstance(t, _ALIAS):
        return _gen_alias(t, cfg, ns)
    if isinstance(t, _t._SpecialGenericAlias):
        return _gen(t.__origin__, cfg, ns)
    if isinstance(t, _t._SpecialForm):
        return {"type": "any"}
    if not isinstance(t, type):
        raise PydanticSchemaGenerationError(f"Unable to generate pydantic-core schema for {t!r}.")
    if t is not skip:
        f = getattr(t, "__get_pydantic_core_schema__", None)
        if f is not None:
            return f(t, _Handler(cfg, ns, own=t))
    if isinstance(t, ModelMetaclass):
        return {"type": "model", "cls": t}
    if issubclass(t, _enum.Enum):
        return {"type": "enum", "cls": t}
    if t in (list, set, frozenset, dict):
        return {"type": t.__name__}
    if t is tuple:
        return core_schema.tuple_variable_schema()
    n = f"{t.__module__}.{t.__qualname__}"
    if n in _NAMED:
        return {"type": _NAMED[n]}
    if t is _abc.Callable:
        return {"type": "callable"}
    if t is type:
        return {"type": "is-instance", "cls": type}
    if n in ("pathlib.Path", "uuid.UUID") or t.__module__ == "ipaddress":
        def conv(v):
            if isinstance(v, t):
                return v
            if isinstance(v, (str, int)) or hasattr(v, "__fspath__"):
                try:
                    return t(v)
                except ValueError as e:
                    raise PydanticCustomError(f"{t.__name__.lower()}_parsing", f"Input should be a valid {t.__name__}, {e}") from None
            raise PydanticCustomError("path_type" if t.__name__ == "Path" else f"{t.__name__.lower()}_type",
                                      "Input is not a valid path" if t.__name__ == "Path" else f"Input should be a valid {t.__name__}")
        return core_schema.no_info_plain_validator_function(conv)
    if hasattr(t, "__dataclass_fields__"):
        return _gen_dataclass(t, cfg)
    if isinstance(t, _t._TypedDictMeta):
        return _gen_typeddict(t, cfg)
    if issubclass(t, tuple) and hasattr(t, "_fields"):
        hints = _t.get_type_hints(t)
        s = core_schema.tuple_schema([_gen(hints.get(f, _t.Any), cfg, ns) for f in t._fields])
        return core_schema.no_info_after_validator_function(lambda v: t(*v), s)
    if t in (_abc.Sequence, _abc.MutableSequence):
        return {"type": "sequence"}
    if t in (_abc.Mapping, _abc.MutableMapping):
        return {"type": "dict"}
    if cfg.get("arbitrary_types_allowed") or t.__module__ == "collections.abc":
        return {"type": "is-instance", "cls": t}
    raise PydanticSchemaGenerationError(
        f"Unable to generate pydantic-core schema for {t!r}. Set `arbitrary_types_allowed=True` in the model_config to ignore this error or implement "
        "`__get_pydantic_core_schema__` on your type to fully support it.\n\nIf you got this error by calling handler(<some type>) within "
        "`__get_pydantic_core_schema__` then you likely need to call `handler.generate_schema(<some type>)` since we do not call "
        "`__get_pydantic_core_schema__` on `<some type>` otherwise to avoid infinite recursion.")


def _gen_alias(t, cfg, ns):
    o, args = t.__origin__, t.__args__
    g = lambda a: _gen(a, cfg, ns)
    if isinstance(o, _t._SpecialForm):
        n = o._name
        if n == "Literal":
            return {"type": "literal", "expected": list(args)}
        return g(args[0])
    if isinstance(o, _t.TypeAliasType):
        return g(_subst(o.__value__, dict(zip(o.__type_params__, args))))
    if not args:
        return g(o)
    if o in (list, set, frozenset, _abc.Sequence, _abc.MutableSequence, _abc.Iterable, _abc.Collection, _abc.Set, _abc.MutableSet):
        n = o.__name__ if o in (list, set, frozenset) else "set" if o in (_abc.Set, _abc.MutableSet) else "sequence"
        return {"type": n, "items_schema": g(args[0])}
    if o is tuple:
        if len(args) == 2 and args[1] is ...:
            return core_schema.tuple_variable_schema(g(args[0]))
        return core_schema.tuple_schema([g(a) for a in args] if args != ((),) else [])
    if o is dict or o in (_abc.Mapping, _abc.MutableMapping):
        return {"type": "dict", "keys_schema": g(args[0]), "values_schema": g(args[1])}
    if o.__name__ in ("defaultdict", "OrderedDict"):
        s = {"type": "dict", "keys_schema": g(args[0]), "values_schema": g(args[1])}
        f = (lambda v: o(v)) if o.__name__ == "OrderedDict" else (lambda v: o(args[1] if isinstance(args[1], type) else _t.get_origin(args[1]), v))
        return core_schema.no_info_after_validator_function(f, s)
    if o.__name__ == "deque":
        return core_schema.no_info_after_validator_function(o, {"type": "sequence", "items_schema": g(args[0])})
    if o is type:
        a = args[0]
        return {"type": "is-subclass", "cls": a} if isinstance(a, type) and a is not _t.Any else {"type": "is-instance", "cls": type}
    if o is _abc.Callable:
        return {"type": "callable"}
    f = getattr(o, "__get_pydantic_core_schema__", None)
    if f is not None and not isinstance(o, ModelMetaclass):
        return f(t, _Handler(cfg, ns, own=o))
    return g(o)


def _gen_dataclass(t, cfg):
    import dataclasses
    hints = _t.get_type_hints(t, include_extras=True)
    fs = {f.name: (f, _core.compile(_gen(hints[f.name], cfg, {}), cfg)) for f in dataclasses.fields(t) if f.init}

    def f(v, st=None):
        if isinstance(v, t):
            return v
        if not isinstance(v, dict):
            raise Invalid([{"type": "dataclass_type", "loc": (), "msg": f"Input should be a dictionary or an instance of {t.__name__}", "input": v}])
        out, errs = {}, []
        for n, (fd, g) in fs.items():
            if n in v:
                try:
                    out[n] = g(v[n], State())
                except Invalid as e:
                    errs += _core.at(n, e.errs)
            elif fd.default is dataclasses.MISSING and fd.default_factory is dataclasses.MISSING:
                errs.append({"type": "missing", "loc": (n,), "msg": "Field required", "input": v})
        if errs:
            raise Invalid(errs)
        return t(**out)
    return core_schema.no_info_plain_validator_function(f)


def _gen_typeddict(t, cfg):
    hints = _t.get_type_hints(t, include_extras=True)
    fs = {n: _core.compile(_gen(h, cfg, {}), cfg) for n, h in hints.items()}

    def f(v):
        if not isinstance(v, dict):
            raise Invalid([{"type": "dict_type", "loc": (), "msg": "Input should be a valid dictionary", "input": v}])
        out, errs = {}, []
        for n, g in fs.items():
            if n in v:
                try:
                    out[n] = g(v[n], State())
                except Invalid as e:
                    errs += _core.at(n, e.errs)
            elif n in t.__required_keys__:
                errs.append({"type": "missing", "loc": (n,), "msg": "Field required", "input": v})
        if errs:
            raise Invalid(errs)
        return out
    return core_schema.no_info_plain_validator_function(f)


# ---------------------------------------------------------------- models
_IGNORED = (_types.FunctionType, property, classmethod, staticmethod, type, _Computed, _ft.cached_property, _ft.singledispatchmethod)


class _Slot:
    """Compiled field: alias keys, validator, serialiser."""
    __slots__ = ("name", "info", "keys", "out", "validate", "ser")


class ModelMetaclass(_ABCMeta):
    def __new__(mcs, name, bases, ns, **kw):
        if ns.get("_pydantic_root_"):
            cls = super().__new__(mcs, name, bases, ns)
            cls.model_fields = {}
            cls.model_computed_fields = {}
            cls.__pydantic_decorators__ = {}
            cls.__private_attributes__ = {}
            cls.__class_vars__ = set()
            cls.__pydantic_slots__ = []
            cls.__pydantic_complete__ = True
            return cls
        generic = ns.pop("__pydantic_generic_metadata__", None)
        cfg = {}
        for b in reversed(bases):
            cfg.update(getattr(b, "model_config", None) or {})
        cfg.update(ns.get("model_config") or {})
        cfg.update({k: kw.pop(k) for k in list(kw) if k in _CONFIG_KEYS})
        ns["model_config"] = cfg
        ann_fn = ns.get("__annotate__")
        ann = {}
        lazy = False
        if ann_fn is not None:
            try:
                ann = ann_fn()
            except NameError:
                ann = {}
                lazy = True
        else:
            ann = ns.get("__annotations__") or {}
        priv = {}
        for b in reversed(bases):
            priv.update(getattr(b, "__private_attributes__", {}))
        defaults = {}
        for n in list(ns):
            v = ns[n]
            if n.startswith("__") or n == "model_config":
                continue
            if isinstance(v, ModelPrivateAttr):
                priv[n] = v
                del ns[n]
            elif isinstance(v, (_Deco,) + _IGNORED) or n in ann and _is_classvar(ann[n]):
                continue
            elif n.startswith("_"):
                if not n.startswith("_abc") and not hasattr(type(v), "__get__"):
                    priv[n] = ModelPrivateAttr(v)
                    del ns[n]
            elif n in ann:
                defaults[n] = v
                del ns[n]
            elif any(n in getattr(b, "__class_vars__", ()) for b in bases):
                continue
            elif not hasattr(type(v), "__get__") and not lazy:
                if any(n in getattr(b, "model_fields", {}) for b in bases):
                    raise PydanticUserError(f"Field {n!r} defined on a base class was overridden by a non-annotated attribute. All field definitions, "
                                            "including overrides, require a type annotation.")
                raise PydanticUserError(f"A non-annotated attribute was detected: `{n} = {v!r}`. All model fields require a type annotation; if `{n}` is "
                                        "not meant to be a field, you may be able to resolve this error by annotating it as a `ClassVar` or updating "
                                        "`model_config['ignored_types']`.")
        for n in ann:
            if n.startswith("_") and not n.startswith("__") and n not in priv and not _is_classvar(ann[n]):
                priv[n] = ModelPrivateAttr()
        cls = super().__new__(mcs, name, bases, ns, **kw)
        cls.__private_attributes__ = priv
        cls.__pydantic_defaults__ = defaults
        cls.__pydantic_generic_metadata__ = generic or {"origin": None, "args": (), "parameters": getattr(cls, "__parameters__", ())}
        cls.__pydantic_complete__ = False
        f = _sys._getframe(1)
        cls.__pydantic_ns__ = f.f_locals if f.f_code.co_name != "<module>" else {}
        decos = {}
        for b in reversed(cls.__mro__[1:]):
            decos.update({k: v for k, v in b.__dict__.get("__pydantic_own_decorators__", {}).items()})
        own = {k: v for k, v in ns.items() if isinstance(v, _Deco)}
        for k in ns:
            decos.pop(k, None)
        cls.__pydantic_own_decorators__ = own
        cls.__pydantic_decorators__ = {**decos, **own}
        comp = {}
        for b in reversed(cls.__mro__):
            comp.update({k: v for k, v in b.__dict__.items() if isinstance(v, _Computed)})
        cls.model_computed_fields = comp
        try:
            _complete(cls)
        except NameError:
            cls.model_fields = _Pending(cls)
            cls.__class_vars__ = {n for n, t in ann.items() if _is_classvar(t)}.union(*[getattr(b, "__class_vars__", ()) for b in bases])
        if getattr(cls, "__pydantic_init_subclass__", None) is not None:
            super(cls, cls).__pydantic_init_subclass__(**kw)
        return cls

    def __getattr__(cls, name):
        p = cls.__dict__.get("__private_attributes__")
        if p and name in p:
            return p[name]
        raise AttributeError(f"type object {cls.__name__!r} has no attribute {name!r}")

    def __instancecheck__(cls, obj):
        return type.__instancecheck__(cls, obj)

    @property
    def __fields__(cls):
        return cls.model_fields


class _Pending(dict):
    """`model_fields` of a class whose annotations cannot be resolved yet."""

    def __init__(self, cls):
        self._cls = cls


_CONFIG_KEYS = {"title", "str_to_lower", "str_to_upper", "str_strip_whitespace", "str_min_length", "str_max_length", "extra", "frozen", "populate_by_name",
                "use_enum_values", "validate_assignment", "arbitrary_types_allowed", "from_attributes", "loc_by_alias", "alias_generator", "ignored_types",
                "allow_inf_nan", "json_schema_extra", "json_encoders", "strict", "revalidate_instances", "ser_json_timedelta", "ser_json_bytes",
                "validate_default", "validate_return", "protected_namespaces", "hide_input_in_errors", "defer_build", "coerce_numbers_to_str",
                "use_attribute_docstrings", "validate_by_name", "validate_by_alias", "serialize_by_alias"}


_ALIAS = (_t._GenericAlias, _types.GenericAlias)


def _eval_ann(t, g, l):
    """Value of an annotation that may contain names in strings."""
    return _t._eval_type(_t._type_convert(t), g, l)


def _subst(t, m):
    """`t` with its type variables replaced."""
    if isinstance(t, _t.TypeVar):
        return m.get(t, t)
    ps = getattr(t, "__parameters__", ())
    if isinstance(ps, tuple) and any(p in m for p in ps):
        return t[tuple(m.get(p, p) for p in ps)]
    return t


def _is_classvar(t):
    if isinstance(t, str):
        return t.split("[")[0].split(".")[-1].strip() == "ClassVar"
    if isinstance(t, _t._AnnotatedAlias):
        t = t.__origin__
    return t is _t.ClassVar or isinstance(t, _ALIAS) and t.__origin__ is _t.ClassVar


def _own_annotations(cls):
    if "__annotate__" in cls.__dict__:
        return cls.__dict__["__annotate__"]()
    return cls.__dict__.get("__annotations__") or {}


def _complete(cls):
    """Resolve annotations, collect fields and compile validators."""
    cfg = cls.model_config
    fields = {}
    cvars = set()
    for b in reversed(cls.__mro__[1:]):
        if isinstance(b, ModelMetaclass) and not b.__dict__.get("_pydantic_root_"):
            if not b.__pydantic_complete__:
                _complete(b)
            for n, fi in b.model_fields.items():
                fields[n] = fi
            cvars |= b.__class_vars__
        elif not isinstance(b, ModelMetaclass) and b is not object and b is not _t.Generic:
            for n, t in _own_annotations(b).items():
                if _is_classvar(t):
                    cvars.add(n)
    meta = cls.__pydantic_generic_metadata__
    g = getattr(_sys.modules.get(cls.__module__), "__dict__", {})
    l = {**cls.__pydantic_ns__, **{p.__name__: p for p in getattr(cls, "__type_params__", ())}, cls.__name__.split("[")[0]: cls}
    ns = {"g": g, "l": l}
    for n, t in _own_annotations(cls).items():
        if _is_classvar(t):
            cvars.add(n)
            continue
        if n.startswith("_") or n == "model_config":
            continue
        t = _eval_ann(t, g, l)
        if _is_classvar(t):
            cvars.add(n)
            continue
        final = t is _t.Final or isinstance(t, _ALIAS) and t.__origin__ is _t.Final
        if final and n in cls.__pydantic_defaults__:
            cvars.add(n)
            type.__setattr__(cls, n, cls.__pydantic_defaults__[n])
            continue
        fields[n] = _field_from(t, cls.__pydantic_defaults__.get(n, PydanticUndefined))
    if meta["origin"] is not None:
        m = dict(zip(meta["origin"].__pydantic_generic_metadata__["parameters"], meta["args"]))
        for n, fi in list(fields.items()):
            t = _subst(fi.annotation, m)
            if t is not fi.annotation:
                import copy
                fi = copy.copy(fi)
                fi.annotation = t
                fields[n] = fi
    cls.__class_vars__ = cvars
    decos = cls.__pydantic_decorators__
    fvs = [(k, d) for k, d in decos.items() if d.kind == "fv"]
    fss = [(k, d) for k, d in decos.items() if d.kind == "fs"]
    for k, d in fvs:
        for f in d.info["fields"]:
            if f != "*" and f not in fields and d.info["check"]:
                raise PydanticUserError(f"Decorators defined with incorrect fields: {cls.__module__}.{cls.__name__}:{id(cls)}.{k} (use check_fields=False "
                                        "if you're inheriting from the model and intended this)")
    slots = []
    for n, fi in fields.items():
        s = _Slot()
        s.name, s.info = n, fi
        gen = cfg.get("alias_generator")
        va, sa = fi.validation_alias, fi.serialization_alias
        if gen is not None and va is None:
            if hasattr(gen, "generate_aliases"):
                _, va, sa2 = gen.generate_aliases(n)
                sa = sa or sa2
            else:
                va = gen(n)
                sa = sa or va
        s.keys = _alias_keys(va, n) if va is not None else (n,)
        if va is not None and (cfg.get("populate_by_name") or cfg.get("validate_by_name")) and n not in s.keys:
            s.keys = s.keys + (n,)
        s.out = sa or n
        sch = _gen(fi.annotation, cfg, ns)
        if not isinstance(fi.annotation, _t._AnnotatedAlias) or fi._constraints:
            extra = {k: v for k, v in fi._constraints.items() if not _has_meta(fi.annotation, k, v)}
            if extra:
                sch = _constrain(sch, extra)
        if fi.discriminator and sch["type"] != "tagged-union" and not (sch["type"] == "nullable" and sch["schema"]["type"] == "tagged-union"):
            sch = _discriminated(sch, fi.discriminator.discriminator if isinstance(fi.discriminator, Discriminator) else fi.discriminator)
        for k, d in fvs:
            if n in d.info["fields"] or "*" in d.info["fields"]:
                w = d.wrapped
                bound = _types.MethodType(w.__func__, cls) if isinstance(w, classmethod) else _fn(w)
                mode = d.info["mode"]
                info = _nargs(w) > (2 if mode == "wrap" else 1)
                sch = core_schema._mk("function-" + mode, function=bound, info=info, field_name=n, **({} if mode == "plain" else {"schema": sch}))
        s.validate = _core.compile(sch, cfg)
        s.ser = _core.serializer(sch)
        for k, d in fss:
            if n in d.info["fields"] or "*" in d.info["fields"]:
                s.ser = _field_ser(d, s.ser)
        slots.append(s)
    cls.__pydantic_slots__ = slots
    cls.__pydantic_mv__ = [[d for d in decos.values() if d.kind == "mv" and d.info["mode"] == m] for m in ("before", "wrap", "after")]
    cls.__pydantic_ms__ = next((d for d in reversed(list(decos.values())) if d.kind == "ms"), None)
    cls.model_fields = fields
    cls.__pydantic_complete__ = True


def _has_meta(ann, k, v):
    return isinstance(ann, _t._AnnotatedAlias) and any(isinstance(m, FieldInfo) and m._constraints.get(k) == v for m in ann.__metadata__)


def _field_ser(d, inner):
    fn = _fn(d.wrapped)
    static = isinstance(d.wrapped, staticmethod)
    wrap = d.info["mode"] == "wrap"
    n = fn.__code__.co_argcount - (0 if static else 1)
    inner = inner or _core.infer
    when = d.info["when"]

    def f(v, st, obj=None):
        if not _core.used(when, v, st):
            return inner(v, st)
        args = () if static else (obj,)
        args += (v,)
        if wrap:
            args += (lambda x, i=None: inner(x, st),)
        if n > 1 + wrap:
            args += (st,)
        r = fn(*args)
        return _core.infer(r, st) if st.mode == "json" else r
    f.takes_obj = True
    return f


class AliasPath:
    def __init__(self, first, *rest):
        self.path = (first,) + rest


class AliasChoices:
    def __init__(self, *choices):
        self.choices = choices


class AliasGenerator:
    def __init__(self, alias=None, validation_alias=None, serialization_alias=None):
        self.a, self.v, self.s = alias, validation_alias, serialization_alias

    def generate_aliases(self, n):
        a = self.a(n) if self.a else None
        return a, self.v(n) if self.v else a, self.s(n) if self.s else a


def _alias_keys(a, name):
    if isinstance(a, AliasChoices):
        return tuple(a.choices)
    return (a,)


def _lookup(data, keys):
    for k in keys:
        if isinstance(k, AliasPath):
            v = data
            try:
                for p in k.path:
                    v = v[p]
                return v, k.path[0]
            except (KeyError, IndexError, TypeError):
                continue
        if k in data:
            return data[k], k
    return PydanticUndefined, None


_setattr = object.__setattr__


def _ready(cls):
    if not cls.__pydantic_complete__:
        try:
            _complete(cls)
        except NameError as e:
            raise PydanticUserError(f"`{cls.__name__}` is not fully defined; you should define `{str(e).split(chr(39))[1]}`, then call "
                                    f"`{cls.__name__}.model_rebuild()`.", code="class-not-fully-defined") from None


def _validate_fields(cls, self, data, st):
    """Fill `self` from the mapping `data`."""
    cfg = cls.model_config
    out = {}
    done = set()
    errs = []
    known = 0
    st.attrs = None
    for s in cls.__pydantic_slots__:
        n = s.name
        v, key = _lookup(data, s.keys)
        if key is None:
            fi = s.info
            if fi.default is PydanticUndefined and fi.default_factory is None:
                errs.append({"type": "missing", "loc": (s.keys[0] if not isinstance(s.keys[0], AliasPath) else s.keys[0].path[0],),
                             "msg": "Field required", "input": data})
                continue
            v = fi.get_default(call_default_factory=True, validated_data=out)
            if fi.validate_default or (fi.validate_default is None and cfg.get("validate_default")):
                try:
                    v = _with_data(s, v, st, out)
                except Invalid as e:
                    errs += _core.at(s.keys[0], e.errs)
                    continue
            out[n] = v
            continue
        known += 1
        try:
            out[n] = _with_data(s, v, st, out)
            done.add(n)
        except PydanticUseDefault:
            out[n] = s.info.get_default(call_default_factory=True)
        except Invalid as e:
            errs += _core.at(key, e.errs)
    extra = cfg.get("extra")
    ext = None
    if extra in ("forbid", "allow"):
        if known < len(data) or extra == "allow":
            names = {k for s in cls.__pydantic_slots__ for k in s.keys if isinstance(k, str)} | {
                k.path[0] for s in cls.__pydantic_slots__ for k in s.keys if isinstance(k, AliasPath)}
            ext = {k: v for k, v in data.items() if k not in names}
            if extra == "forbid":
                errs += [{"type": "extra_forbidden", "loc": (k,), "msg": "Extra inputs are not permitted", "input": v} for k, v in ext.items()]
                ext = None
    if errs:
        raise Invalid(errs)
    d = self.__dict__
    d.update(out)
    if ext is not None:
        d["__pydantic_extra__"] = ext
        done |= set(ext)
    d["__pydantic_fields_set__"] = done
    return self


class _DataState(State):
    __slots__ = ("data",)


def _with_data(s, v, st, data):
    old = _DataState.__dict__ and getattr(st, "data", None)
    st.data = data
    try:
        return s.validate(v, st)
    finally:
        st.data = old


def _build(cls, self, data, st):
    """Whole-model validation: model validators around field validation."""
    before, wrap, after = cls.__pydantic_mv__

    def run(data, self=self):
        if isinstance(data, cls) and self is None:
            return data
        if isinstance(data, BaseModel) and cls.model_config.get("from_attributes") or (
                not isinstance(data, _abc.Mapping) and cls.model_config.get("from_attributes") and hasattr(data, "__dict__")):
            data = {k: getattr(data, k) for s in cls.__pydantic_slots__ for k in s.keys if isinstance(k, str) and hasattr(data, k)}
        if not isinstance(data, _abc.Mapping):
            raise Invalid([{"type": "model_type", "loc": (), "msg": f"Input should be a valid dictionary or instance of {cls.__name__}", "input": data,
                            "ctx": {"class_name": cls.__name__}}])
        obj = self if self is not None else cls.__new__(cls)
        _validate_fields(cls, obj, data, st)
        _init_private(cls, obj)
        if cls.model_post_init is not BaseModel.model_post_init:
            _core.user(cls.model_post_init, (obj, st.context), data)
        return obj
    f = run
    for d in wrap:
        f = _wrap_model(cls, d, f, st)
    raw = data
    for d in reversed(before):
        w = d.wrapped
        fn = _types.MethodType(w.__func__, cls) if isinstance(w, classmethod) else _fn(w)
        data = _core.user(fn, (data, ValidationInfo(st)) if _nargs(w) > 1 else (data,), raw)
    r = f(data)
    for d in after:
        fn = _fn(d.wrapped)
        r = _core.user(fn, (r, ValidationInfo(st)) if fn.__code__.co_argcount > 1 else (r,), raw)
    return r


def _wrap_model(cls, d, inner, st):
    w = d.wrapped
    fn = _types.MethodType(w.__func__, cls) if isinstance(w, classmethod) else _fn(w)

    def handler(x):
        try:
            return inner(x)
        except Invalid as e:
            raise ValidationError(cls.__name__, e.errs) from None
    return lambda data: _core.user(fn, (data, handler, ValidationInfo(st)) if _nargs(w) > 2 else (data, handler), data)


def _init_private(cls, obj):
    for n, p in cls.__private_attributes__.items():
        v = p.get_default()
        if v is not PydanticUndefined:
            obj.__dict__[n] = v


_generic_cache = {}


class BaseModel(metaclass=ModelMetaclass):
    _pydantic_root_ = True
    model_config = {}

    def __init__(self, /, **data):
        cls = type(self)
        if not cls.__pydantic_complete__:
            _ready(cls)
        try:
            r = _build(cls, self, data, _DataState())
        except Invalid as e:
            errs = e.errs
        else:
            if r is not self:
                self.__dict__.update(r.__dict__)
            return
        raise ValidationError(cls.model_config.get("title") or cls.__name__, errs)

    @classmethod
    def __pydantic_validate__(cls, v, st):
        if isinstance(v, cls):
            if cls.model_config.get("revalidate_instances") != "always":
                return v
            v = dict(v)
        if not cls.__pydantic_complete__:
            _ready(cls)
        s2 = _DataState(st.strict, st.mode, st.context)
        if cls.__init__ is not BaseModel.__init__ and isinstance(v, dict):
            return _core.user(lambda: cls(**v), (), v)
        return _build(cls, None, v, s2)

    @classmethod
    def __class_getitem__(cls, params):
        if not isinstance(params, tuple):
            params = (params,)
        params = tuple(map(_t._type_convert, params))
        if cls is BaseModel:
            raise TypeError("Type parameters should be placed on typing.Generic, not BaseModel")
        ps = cls.__pydantic_generic_metadata__["parameters"]
        if not ps:
            raise TypeError(f"{cls} cannot be parametrized because it does not inherit from typing.Generic")
        if len(ps) != len(params):
            raise TypeError(f"Too {'many' if len(params) > len(ps) else 'few'} arguments for {cls}; actual {len(params)}, expected {len(ps)}")
        if params == tuple(ps):
            return cls
        key = (cls, params)
        try:
            r = _generic_cache.get(key)
        except TypeError:
            r = key = None
        if r is None:
            name = f"{cls.__name__}[{', '.join(a.__name__ if isinstance(a, type) else _t._type_repr(a) for a in params)}]"
            r = type(cls)(name, (cls,), {"__module__": cls.__module__, "__qualname__": name, "__pydantic_generic_metadata__": {
                "origin": cls, "args": params, "parameters": _t._collect_parameters(params)}})
            r.__parameters__ = _t._collect_parameters(params)
            if key is not None:
                _generic_cache[key] = r
        return r

    @classmethod
    def __pydantic_init_subclass__(cls, **kw):
        pass

    # -- construction ------------------------------------------------------
    @classmethod
    def _run(cls, obj, st):
        try:
            return cls.__pydantic_validate__(obj, st)
        except Invalid as e:
            errs = e.errs
        raise ValidationError(cls.model_config.get("title") or cls.__name__, errs)

    @classmethod
    def model_validate(cls, obj, *, strict=None, from_attributes=None, context=None, by_alias=None, by_name=None):
        if from_attributes and not isinstance(obj, (dict, cls)):
            _ready(cls)
            obj = {s.keys[0]: getattr(obj, s.name) for s in cls.__pydantic_slots__ if hasattr(obj, s.name)}
        return cls._run(obj, State(strict, "python", context))

    @classmethod
    def model_validate_json(cls, data, *, strict=None, context=None, by_alias=None, by_name=None):
        try:
            v = _json.loads(data)
        except ValueError as e:
            err = {"type": "json_invalid", "loc": (), "msg": f"Invalid JSON: {e}", "input": data}
        else:
            return cls._run(v, State(strict, "json", context))
        raise ValidationError(cls.__name__, [err])

    @classmethod
    def model_validate_strings(cls, obj, *, strict=None, context=None):
        return cls._run(obj, State(strict, "python", context))

    @classmethod
    def model_construct(cls, _fields_set=None, **values):
        _ready(cls)
        m = cls.__new__(cls)
        out = {}
        done = set()
        for s in cls.__pydantic_slots__:
            v, k = _lookup(values, s.keys + (s.name,))
            if k is not None:
                out[s.name] = v
                done.add(s.name)
            elif not s.info.is_required():
                out[s.name] = s.info.get_default(call_default_factory=True, validated_data=out)
        m.__dict__.update(out)
        m.__dict__["__pydantic_fields_set__"] = done if _fields_set is None else _fields_set
        if cls.model_config.get("extra") == "allow":
            m.__dict__["__pydantic_extra__"] = {k: v for k, v in values.items() if k not in out}
        _init_private(cls, m)
        return m

    @classmethod
    def model_rebuild(cls, *, force=False, raise_errors=True, _parent_namespace_depth=2, _types_namespace=None):
        if cls.__pydantic_complete__ and not force:
            return None
        f = _sys._getframe(1)
        cls.__pydantic_ns__ = {**cls.__pydantic_ns__, **f.f_locals, **(_types_namespace or {})}
        try:
            _complete(cls)
        except NameError as e:
            if raise_errors:
                raise PydanticUndefinedAnnotation(str(e)) from None
            return False
        return True

    def model_post_init(self, context, /):
        pass

    # -- attributes --------------------------------------------------------
    def __getattr__(self, name):
        if not name.startswith("__"):
            e = self.__dict__.get("__pydantic_extra__")
            if e and name in e:
                return e[name]
        raise AttributeError(f"{type(self).__name__!r} object has no attribute {name!r}")

    def __setattr__(self, name, value):
        cls = type(self)
        if name.startswith("_"):
            _setattr(self, name, value)
            return
        if name in cls.__class_vars__:
            raise AttributeError(f"{name!r} is a ClassVar of `{cls.__name__}` and cannot be set on an instance. If you want to set a value on the class, use "
                                 f"`{cls.__name__}.{name} = value`.")
        cfg = cls.model_config
        frozen = cfg.get("frozen")
        fi = cls.model_fields.get(name)
        if frozen or (fi is not None and fi.frozen):
            raise ValidationError(cls.__name__, [{"type": "frozen_instance" if frozen else "frozen_field", "loc": (name,),
                                                  "msg": "Instance is frozen" if frozen else "Field is frozen", "input": value}])
        if fi is None:
            a = getattr(cls, name, None)
            if isinstance(a, property):
                a.__set__(self, value)
                return
            if isinstance(a, _ft.cached_property):
                self.__dict__[name] = value
                return
            if cfg.get("extra") != "allow":
                raise ValueError(f'"{cls.__name__}" object has no field "{name}"')
            self.__dict__.setdefault("__pydantic_extra__", {})[name] = value
            return
        if cfg.get("validate_assignment"):
            s = next(s for s in cls.__pydantic_slots__ if s.name == name)
            st = _DataState()
            try:
                value = _with_data(s, value, st, {k: v for k, v in self.__dict__.items() if k != name and k in cls.model_fields})
            except Invalid as e:
                raise ValidationError(cls.__name__, _core.at(name, e.errs)) from None
            old = self.__dict__.get(name)
            self.__dict__[name] = value
            try:
                for d in cls.__pydantic_mv__[2]:
                    _core.user(_fn(d.wrapped), (self,), value)
            except Invalid as e:
                self.__dict__[name] = old
                raise ValidationError(cls.__name__, e.errs) from None
        else:
            self.__dict__[name] = value
        self.__dict__["__pydantic_fields_set__"].add(name)

    def __delattr__(self, name):
        if type(self).model_config.get("frozen") and not name.startswith("_"):
            raise ValidationError(type(self).__name__, [{"type": "frozen_instance", "loc": (name,), "msg": "Instance is frozen", "input": None}])
        object.__delattr__(self, name)

    @property
    def model_fields_set(self):
        return self.__dict__["__pydantic_fields_set__"]

    @property
    def model_extra(self):
        return self.__dict__.get("__pydantic_extra__", {} if type(self).model_config.get("extra") == "allow" else None)

    def __iter__(self):
        fs = type(self).model_fields
        d = self.__dict__
        yield from [(k, d[k]) for k in fs if k in d]
        yield from (d.get("__pydantic_extra__") or {}).items()

    def __eq__(self, other):
        if not isinstance(other, BaseModel):
            return NotImplemented
        a = type(self).__pydantic_generic_metadata__["origin"] or type(self)
        b = type(other).__pydantic_generic_metadata__["origin"] or type(other)
        if a is not b:
            return False
        x, y = self.__dict__, other.__dict__
        cached = None
        for k in type(self).model_fields:
            if x.get(k, cached) != y.get(k, cached):
                return False
        for k in type(self).__private_attributes__:
            if x.get(k) != y.get(k):
                return False
        return x.get("__pydantic_extra__") == y.get("__pydantic_extra__")

    def __init_subclass__(cls, **kw):
        super().__init_subclass__(**{k: v for k, v in kw.items() if k not in _CONFIG_KEYS})
        if cls.model_config.get("frozen") and "__hash__" not in cls.__dict__ and "__eq__" not in cls.__dict__:
            if cls.__hash__ is None or cls.__hash__ is object.__hash__ or cls.__hash__ is _frozen_hash:
                cls.__hash__ = _frozen_hash

    def __repr_args__(self):
        cls = type(self)
        d = self.__dict__
        for n, fi in cls.model_fields.items():
            if n in d and fi.repr:
                yield n, d[n] if d[n] is not self else "..."
        yield from (d.get("__pydantic_extra__") or {}).items()
        for n, c in cls.model_computed_fields.items():
            if c.repr:
                yield n, getattr(self, n)

    def __repr__(self):
        return f"{type(self).__name__}({', '.join(f'{k}={v!r}' for k, v in self.__repr_args__())})"

    def __str__(self):
        return " ".join(f"{k}={v!r}" for k, v in self.__repr_args__())

    # -- copying -----------------------------------------------------------
    def __copy__(self):
        m = type(self).__new__(type(self))
        d = m.__dict__
        d.update(self.__dict__)
        if "__pydantic_fields_set__" in d:
            d["__pydantic_fields_set__"] = set(d["__pydantic_fields_set__"])
        if d.get("__pydantic_extra__") is not None:
            d["__pydantic_extra__"] = dict(d["__pydantic_extra__"])
        return m

    def __deepcopy__(self, memo=None):
        import copy
        m = type(self).__new__(type(self))
        m.__dict__.update(copy.deepcopy(dict(self.__dict__), memo))
        return m

    def __replace__(self, **changes):
        return self.model_copy(update=changes)

    def model_copy(self, *, update=None, deep=False):
        m = self.__deepcopy__() if deep else self.__copy__()
        if update:
            d = m.__dict__
            if type(self).model_config.get("extra") == "allow":
                for k, v in update.items():
                    (d if k in type(self).model_fields else d.setdefault("__pydantic_extra__", {}))[k] = v
            else:
                d.update(update)
            d["__pydantic_fields_set__"].update(update)
        return m
    copy = model_copy

    # -- serialisation -----------------------------------------------------
    def __pydantic_serialize__(self, st, cls=None, inc=None, exc=None):
        cls = type(self)
        ms = cls.__pydantic_ms__
        if ms is not None and _core.used(ms.info["when"], self, st):
            fn = ms.wrapped
            args = (self,)
            if ms.info["mode"] == "wrap":
                args += (lambda m, i=None: m._fields_dict(st, inc, exc),)
            if fn.__code__.co_argcount > len(args):
                args += (st,)
            r = fn(*args)
            return _core.infer(r, st) if st.mode == "json" else r
        return self._fields_dict(st, inc, exc)

    def _fields_dict(self, st, inc, exc):
        out = {}
        d = self.__dict__
        cls = type(self)
        unset = d.get("__pydantic_fields_set__", ()) if st.exclude_unset else None
        for s in cls.__pydantic_slots__:
            n = s.name
            if n not in d or (inc is not None and n not in inc) or (exc is not None and _core.excluded(exc, n)) or s.info.exclude or (unset is not None and n not in unset):
                continue
            v = d[n]
            if st.exclude_none and v is None:
                continue
            if st.exclude_defaults and not s.info.is_required() and v == s.info.get_default(call_default_factory=True):
                continue
            f = s.ser
            if f is None:
                r = _core.infer(v, st, _core.narrow(inc, n), _core.narrow(exc, n))
            elif getattr(f, "takes_obj", False):
                r = f(v, st, self)
            else:
                r = f(v, st)
            out[s.out if st.by_alias else n] = r
        for n, v in (d.get("__pydantic_extra__") or {}).items():
            if not (st.exclude_none and v is None) and (exc is None or not _core.excluded(exc, n)) and (inc is None or n in inc):
                out[n] = _core.infer(v, st)
        if not st.round_trip:
            for n, c in cls.model_computed_fields.items():
                if (inc is None or n in inc) and (exc is None or not _core.excluded(exc, n)):
                    v = getattr(self, n)
                    if not (st.exclude_none and v is None):
                        out[c.alias if st.by_alias and c.alias else n] = _core.infer(v, st)
        return out

    def model_dump(self, *, mode="python", include=None, exclude=None, context=None, by_alias=None, exclude_unset=False, exclude_defaults=False,
                   exclude_none=False, round_trip=False, warnings=True, fallback=None, serialize_as_any=False):
        if by_alias is None:
            by_alias = type(self).model_config.get("serialize_by_alias", False)
        st = SerState(mode, by_alias, exclude_unset, exclude_defaults, exclude_none, round_trip, context, fallback)
        return self.__pydantic_serialize__(st, None, include, exclude)

    def model_dump_json(self, *, indent=None, ensure_ascii=False, **kw):
        return _json.dumps(self.model_dump(mode="json", **kw), indent=indent, separators=None if indent is not None else (",", ":"), ensure_ascii=ensure_ascii)

    def dict(self, **kw):
        return self.model_dump(**kw)

    def json(self, **kw):
        return self.model_dump_json(**kw)

    @classmethod
    def parse_obj(cls, obj):
        return cls.model_validate(obj)

    @classmethod
    def model_json_schema(cls, by_alias=True, ref_template="#/$defs/{model}", schema_generator=None, mode="validation"):
        from pydantic.json_schema import model_json_schema
        return model_json_schema(cls, by_alias, ref_template)


def _frozen_hash(self):
    d = self.__dict__
    return hash((type(self),) + tuple([d[n] for n in type(self).model_fields]))


class RootModel(BaseModel, _t.Generic[_t.TypeVar("RootModelRootType")]):
    root: _t.TypeVar("RootModelRootType") = Field()

    def __init__(self, /, root=PydanticUndefined, **data):
        if root is PydanticUndefined:
            root = data if data else PydanticUndefined
        super().__init__(**({} if root is PydanticUndefined else {"root": root}))

    @classmethod
    def __pydantic_validate__(cls, v, st):
        return v if isinstance(v, cls) else _build(cls, None, {"root": v}, _DataState(st.strict, st.mode, st.context))

    def __pydantic_serialize__(self, st, cls=None, inc=None, exc=None):
        s = type(self).__pydantic_slots__[0]
        return s.ser(self.root, st) if s.ser else _core.infer(self.root, st, inc, exc)


_T = RootModel.__parameters__[0]
RootModel.model_fields = {"root": _field_from(_T, PydanticUndefined)}
RootModel.__pydantic_slots__[0].info = RootModel.model_fields["root"]
RootModel.__pydantic_generic_metadata__["parameters"] = (_T,)


class TypeAdapter:
    def __init__(self, type, *, config=None, _parent_depth=2, module=None):
        f = _sys._getframe(1)
        self._type = type
        self.core_schema = _gen(type, config or {}, {"g": f.f_globals, "l": f.f_locals})
        self._v = _core.compile(self.core_schema, config or {})
        self._s = _core.serializer(self.core_schema) or _core.infer
        self._title = _core.label(self.core_schema)

    def __class_getitem__(cls, item):
        return cls

    def _run(self, v, st):
        try:
            return self._v(v, st)
        except Invalid as e:
            errs = e.errs
        raise ValidationError(self._title, errs)

    def validate_python(self, v, /, *, strict=None, from_attributes=None, context=None):
        return self._run(v, _DataState(strict, "python", context))

    def validate_json(self, data, /, *, strict=None, context=None):
        return self._run(_json.loads(data), _DataState(strict, "json", context))

    def dump_python(self, v, /, *, mode="python", by_alias=False, exclude_none=False, exclude_unset=False, exclude_defaults=False, **kw):
        return self._s(v, SerState(mode, by_alias, exclude_unset, exclude_defaults, exclude_none))

    def dump_json(self, v, /, *, indent=None, **kw):
        return _json.dumps(self.dump_python(v, mode="json", **kw), indent=indent, separators=None if indent else (",", ":"), ensure_ascii=False).encode()


def create_model(model_name, /, *, __config__=None, __doc__=None, __base__=None, __module__=None, __validators__=None, __cls_kwargs__=None, **fields):
    bases = (BaseModel,) if __base__ is None else __base__ if isinstance(__base__, tuple) else (__base__,)
    ann, ns = {}, {}
    for n, d in fields.items():
        if isinstance(d, tuple):
            ann[n], ns[n] = d
            if ns[n] is ...:
                del ns[n]
        elif isinstance(d, type) or not isinstance(d, (int, str, float, list, dict, FieldInfo)):
            ann[n] = d
        else:
            ann[n], ns[n] = type(d), d
    ns.update(__validators__ or {})
    ns["__annotations__"] = ann
    ns["__module__"] = __module__ or _sys._getframemodulename(1) or "__main__"
    ns["__qualname__"] = model_name
    if __doc__:
        ns["__doc__"] = __doc__
    if __config__:
        ns["model_config"] = __config__
    return _types.new_class(model_name, bases, __cls_kwargs__ or {}, lambda d: d.update(ns))


def validate_call(func=None, /, *, config=None, validate_return=False):
    def dec(f):
        import inspect
        hints = _t.get_type_hints(f, include_extras=True)
        sig = inspect.signature(f)
        vs = {n: _core.compile(_gen(hints[n], config or {}, {}), config or {}) for n in sig.parameters if n in hints}

        @_ft.wraps(f)
        def w(*a, **k):
            b = sig.bind(*a, **k)
            errs = []
            for n, v in list(b.arguments.items()):
                if n in vs:
                    kind = sig.parameters[n].kind
                    try:
                        if kind == 2:
                            b.arguments[n] = tuple(vs[n](x, _DataState()) for x in v)
                        elif kind == 4:
                            b.arguments[n] = {q: vs[n](x, _DataState()) for q, x in v.items()}
                        else:
                            b.arguments[n] = vs[n](v, _DataState())
                    except Invalid as e:
                        errs += _core.at(n, e.errs)
            if errs:
                raise ValidationError(f.__name__, errs)
            return f(*b.args, **b.kwargs)
        return w
    return dec(func) if func is not None else dec


def with_config(config):
    return lambda c: c


# ---------------------------------------------------------------- constrained types
def conint(**kw): return _t.Annotated[int, Field(**kw)]
def confloat(**kw): return _t.Annotated[float, Field(**kw)]
def constr(**kw): return _t.Annotated[str, StringConstraints(**kw)]
def conbytes(**kw): return _t.Annotated[bytes, Field(**kw)]
def conlist(item_type, **kw): return _t.Annotated[list[item_type], Field(**kw)]


PositiveInt, NegativeInt = conint(gt=0), conint(lt=0)
NonNegativeInt, NonPositiveInt = conint(ge=0), conint(le=0)
PositiveFloat, NonNegativeFloat, NegativeFloat = confloat(gt=0), confloat(ge=0), confloat(lt=0)
FiniteFloat = confloat(allow_inf_nan=False)
StrictInt, StrictStr, StrictBool = _t.Annotated[int, Strict()], _t.Annotated[str, Strict()], _t.Annotated[bool, Strict()]
StrictFloat, StrictBytes = _t.Annotated[float, Strict()], _t.Annotated[bytes, Strict()]


class _Secret:
    def __init__(self, v):
        self._v = v

    def get_secret_value(self):
        return self._v

    def __eq__(self, o):
        return type(o) is type(self) and self._v == o._v

    def __hash__(self):
        return hash(self._v)

    def __len__(self):
        return len(self._v)

    def __str__(self):
        return "**********" if self._v else ""

    def __repr__(self):
        return f"{type(self).__name__}({str(self)!r})"

    @classmethod
    def __get_pydantic_core_schema__(cls, source, handler):
        inner = {"type": "str" if cls.__name__ == "SecretStr" else "bytes"}
        return {"type": "union", "choices": [{"type": "is-instance", "cls": cls}, core_schema.no_info_after_validator_function(cls, inner)],
                "serialization": core_schema.plain_serializer_function_ser_schema(str, when_used="json")}


class SecretStr(_Secret):
    pass


class SecretBytes(_Secret):
    pass


AnyUrl = HttpUrl = AnyHttpUrl = str
FilePath = DirectoryPath = NewPath = __import__("pathlib").Path
Json = _t.Any
OnErrorOmit = _t.Annotated
