"""Data validation using type hints: a replacement for pydantic, written for leanSpec.

It has the usual types, models and validators, and gives what pydantic 2.14 gives (`tests/replacements/pydantic_subset.py` compares them); what it knows
of but does not do raises NotImplementedError. The words of an error may differ, not its place nor its type."""
import collections as _coll
import collections.abc as _abc
import enum as _enum
import functools as _ft
import json as _json
import sys as _sys
import types as _types
import typing as _t
from abc import ABCMeta as _ABCMeta
import annotated_types as _at
import pydantic_core as _core
from pydantic_core import (ValidationError, PydanticUndefined, PydanticCustomError, PydanticKnownError, PydanticOmit, PydanticUseDefault,
                           core_schema, Invalid, State, SerState, ValidationInfo)
from pydantic_core.core_schema import CoreSchema, SerializationInfo, FieldSerializationInfo, SerializerFunctionWrapHandler, ValidatorFunctionWrapHandler

VERSION = __version__ = "2.14.4"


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


def _refuse(what):
    raise NotImplementedError(f"pydantic (the replacement of LeanPython): {what}")


# options of a configuration: those that work here, then those that are accepted because their usual value, given here, is all there is
_CONFIG_KEYS = {"title", "str_to_lower", "str_to_upper", "str_strip_whitespace", "str_min_length", "str_max_length", "extra", "frozen", "populate_by_name",
                "use_enum_values", "validate_assignment", "arbitrary_types_allowed", "from_attributes", "loc_by_alias", "alias_generator", "ignored_types",
                "allow_inf_nan", "json_schema_extra", "strict", "revalidate_instances", "validate_default", "protected_namespaces", "defer_build",
                "coerce_numbers_to_str", "validate_by_name", "validate_by_alias", "serialize_by_alias", "regex_engine", "cache_strings"}
_CONFIG_USUAL = {"json_encoders": None, "ser_json_timedelta": "iso8601", "ser_json_temporal": "iso8601", "val_temporal_unit": "infer", "ser_json_bytes": "utf8",
                 "val_json_bytes": "utf8", "ser_json_inf_nan": "null", "validate_return": False, "hide_input_in_errors": False, "plugin_settings": None,
                 "schema_generator": None, "json_schema_serialization_defaults_required": False, "json_schema_mode_override": None, "validation_error_cause": False,
                 "use_attribute_docstrings": False, "url_preserve_empty_path": False, "polymorphic_serialization": None, "model_title_generator": None,
                 "field_title_generator": None}


def _config(c):
    """The configuration `c`, when all of it is supported."""
    for k, v in (c or {}).items():
        if k in _CONFIG_KEYS:
            continue
        if k not in _CONFIG_USUAL or v != _CONFIG_USUAL[k]:
            _refuse(f"the configuration {k}={v!r}")
    c = c or {}
    if c.get("extra") not in (None, "ignore", "allow", "forbid"):
        raise _core.SchemaError(f"Invalid extra_behavior: `{c['extra']}`")
    if c.get("regex_engine") not in (None, "rust-regex", "python-re"):
        raise _core.SchemaError(f"Invalid regex_engine: {c['regex_engine']!r}")
    if c.get("revalidate_instances") == "subclass-instances":
        _refuse("the configuration revalidate_instances='subclass-instances'")
    if c.get("validate_by_alias") is False and not c.get("validate_by_name"):
        raise PydanticUserError("Setting both `validate_by_name` and `validate_by_alias` to False results in no valid field values.",
                                code="validate-by-alias-and-name-false")
    return c


class ConfigDict(dict):
    def __new__(cls, *a, **k):
        return dict(*a, **k)


GetCoreSchemaHandler = GetJsonSchemaHandler = _t.Any


# ---------------------------------------------------------------- fields
_CONSTRAINTS = ("gt", "ge", "lt", "le", "multiple_of", "min_length", "max_length", "pattern", "strict", "allow_inf_nan", "strip_whitespace", "to_lower",
                "to_upper", "max_digits", "decimal_places")


_META = {"strict": lambda v: Strict(v), "gt": _at.Gt, "ge": _at.Ge, "lt": _at.Lt, "le": _at.Le, "multiple_of": _at.MultipleOf, "min_length": _at.MinLen,
         "max_length": _at.MaxLen, "allow_inf_nan": lambda v: AllowInfNan(v)}
_GENERAL = ("pattern", "max_digits", "decimal_places", "union_mode", "coerce_numbers_to_str")
_FIELD_KEYS = ("default", "default_factory", "alias", "alias_priority", "validation_alias", "serialization_alias", "title", "description", "examples", "exclude",
               "discriminator", "deprecated", "json_schema_extra", "frozen", "validate_default", "repr", "init", "init_var", "kw_only")


class _General(_at.BaseMetadata):
    """Constraints without a class of their own in `annotated_types`."""

    def __init__(self, kw):
        self.__dict__.update(kw)

    def __repr__(self):
        return f"_PydanticGeneralMetadata({', '.join(f'{k}={v!r}' for k, v in self.__dict__.items())})"

    def __eq__(self, o):
        return isinstance(o, _General) and self.__dict__ == o.__dict__


def _metadata(kw):
    """The metadata that say what the constraints in the arguments of `Field` do; they are taken out of `kw`."""
    out = [_META[k](v) for k in _META if (v := kw.pop(k, None)) is not None]
    rest = {k: v for k in _GENERAL if (v := kw.pop(k, None)) is not None}
    return out + [_General(rest)] if rest else out


def _display(t):
    """A type as pydantic writes it."""
    if isinstance(t, (_types.FunctionType, _types.BuiltinFunctionType)):
        return t.__name__
    if t is ...:
        return "..."
    if not isinstance(t, (type, _t._Final, _types.GenericAlias, _types.UnionType, _t.TypeAliasType, _t.TypeVar, _t.NewType)):
        t = type(t)
    args = _t.get_args(t)
    if isinstance(t, (_t._UnionGenericAlias, _types.UnionType)):
        return f"Union[{', '.join(map(_display, args))}]"
    if args and not isinstance(t, _t._AnnotatedAlias):
        shown = ", ".join(map(repr if _t.get_origin(t) is _t.Literal else _display, args))
        n = getattr(t, "__qualname__", None)
        return f"{n}[{shown}]" if n else repr(t).replace("typing.", "")
    return t.__qualname__ if isinstance(t, type) else repr(t).replace("typing.", "")


class FieldInfo:
    """What is known of a field. `_given`: names of the attributes that were set."""
    init_var = init = kw_only = None

    def __init__(self, *, annotation=None, **kw):
        self.metadata = _metadata(kw)
        self.annotation = annotation
        given = {k: v for k, v in kw.items() if v is not PydanticUndefined}
        for k in given:
            if k not in _FIELD_KEYS and given[k] is not None:
                _refuse(f"Field({k}={given[k]!r})")
        if given.get("default") is ...:
            del given["default"]
        if given.get("default_factory") is not None and "default" in given:
            raise TypeError("cannot specify both default and default_factory")
        given = {k: v for k, v in given.items() if v is not None or k == "default"}
        if "alias" in given:
            given.setdefault("alias_priority", 2)
            given.setdefault("validation_alias", given["alias"])
            given.setdefault("serialization_alias", given["alias"])
        if not isinstance(given.get("alias", ""), str):
            raise TypeError("Invalid `alias` type. it should be `str`")
        if not isinstance(given.get("serialization_alias", ""), str):
            raise TypeError("Invalid `serialization_alias` type. it should be `str`")
        self._set(given)

    def _set(self, given):
        self._given = given
        for k in _FIELD_KEYS:
            setattr(self, k, given.get(k, PydanticUndefined if k == "default" else True if k == "repr" else None))

    @staticmethod
    def _merge(annotation, metas, default):
        """The field with this annotation (without `Annotated`), these metadata and this default, which may be a `Field(...)`."""
        info = FieldInfo.__new__(FieldInfo)
        info.annotation = annotation
        info.metadata = []
        given = {}
        for m in metas + ([default] if isinstance(default, FieldInfo) else []):
            if isinstance(m, FieldInfo):
                info.metadata += m.metadata
                if "default" in m._given:
                    given.pop("default_factory", None)
                if "default_factory" in m._given:
                    given.pop("default", None)
                given.update(m._given)
            else:
                info.metadata.append(m)
        if default is not PydanticUndefined and default is not ... and not isinstance(default, FieldInfo):
            given.pop("default_factory", None)
            given["default"] = default
        info._set(given)
        return info

    def is_required(self):
        return self.default is PydanticUndefined and self.default_factory is None

    @property
    def default_factory_takes_validated_data(self):
        f = self.default_factory
        return None if f is None else isinstance(f, _types.FunctionType) and f.__code__.co_argcount - len(f.__defaults__ or ()) == 1

    def get_default(self, *, call_default_factory=False, validated_data=None):
        f = self.default_factory
        if f is not None:
            return None if not call_default_factory else f(validated_data) if self.default_factory_takes_validated_data else f()
        d = self.default
        if type(d) in (int, str, float, bool, bytes, type(None), type):
            return d
        if type(d) is tuple and not any(isinstance(x, (list, dict, set, tuple)) or hasattr(x, "__dict__") for x in d):
            return d
        import copy
        if isinstance(d, (type, _types.FunctionType, _types.BuiltinFunctionType, _enum.Enum, FieldInfo)):
            return d
        return copy.deepcopy(d) if d else copy.copy(d) if type(d) in (list, dict, set) else d

    @staticmethod
    def from_annotation(annotation):
        return _field_from(annotation, PydanticUndefined)

    @staticmethod
    def from_annotated_attribute(annotation, default):
        return _field_from(annotation, default)

    def __repr__(self):
        a = [f"annotation={_display(self.annotation)}", f"required={self.is_required()}"]
        for k in _FIELD_KEYS:
            v = getattr(self, k)
            if v is None and k != "default" or v is PydanticUndefined or k == "repr" and v is True or k == "frozen" and v is False or (
                    k in ("validation_alias", "serialization_alias") and v == self.alias):
                continue
            a.append(f"{k}={getattr(v, '__name__', None) or repr(v) if k == 'default_factory' else repr(v)}")
        if self.metadata:
            a.append(f"metadata={self.metadata!r}")
        return f"FieldInfo({', '.join(a)})"


def Field(default=PydanticUndefined, *, default_factory=PydanticUndefined, **kw):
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
    metas = []
    while isinstance(ann, _t._AnnotatedAlias):
        metas = list(ann.__metadata__) + metas
        ann = ann.__origin__
    return FieldInfo._merge(ann, metas, default)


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
    if not isinstance(f, (type, _types.BuiltinFunctionType, _types.MethodDescriptorType)) and callable(f):
        import inspect
        return len([p for p in inspect.signature(f).parameters.values() if p.kind < 2 and p.default is p.empty])
    return 1


def field_validator(field, /, *fields, mode="after", check_fields=None, json_schema_input_type=PydanticUndefined):
    if not isinstance(field, str):
        raise PydanticUserError("`@field_validator` should be used with fields and keyword arguments, not bare. E.g. usage should be `@validator('<field_name>', ...)`")

    if json_schema_input_type is not PydanticUndefined:
        _refuse("json_schema_input_type")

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
    def __init__(self, prop, alias=None, repr=True, title=None, description=None):
        self.prop, self.alias, self.repr, self.title, self.description = prop, alias, repr, title, description

    def __set_name__(self, owner, name):
        self.name = name
        if hasattr(self.prop, "__set_name__"):
            self.prop.__set_name__(owner, name)

    def __get__(self, obj, cls=None):
        return self if obj is None else self.prop.__get__(obj, cls)

    def __getattr__(self, n):
        if n.startswith("__"):
            raise AttributeError(n)
        return getattr(self.prop, n)

    @property
    def return_type(self):
        f = self.prop.fget if isinstance(self.prop, property) else self.prop.func
        return _t.get_type_hints(f, include_extras=True).get("return", PydanticUndefined)


def computed_field(f=None, /, *, alias=None, repr=True, title=None, description=None, **kw):
    _core._refuse("computed_field", {k: v for k, v in kw.items() if v is not PydanticUndefined and (k, v) != ("alias_priority", 2)})
    dec = lambda f: _Computed(f if isinstance(f, (property, _ft.cached_property)) else property(f), alias, repr, title, description)
    return dec(f) if f is not None else dec


class _FnMarker:
    def __init__(self, func, json_schema_input_type=PydanticUndefined):
        if json_schema_input_type is not PydanticUndefined and json_schema_input_type is not _t.Any:
            _refuse("json_schema_input_type")
        self.func = func

    def __repr__(self):
        return f"{type(self).__name__}(func={self.func!r}{'' if type(self) is AfterValidator else ', json_schema_input_type=PydanticUndefined'})"

    def __eq__(self, o):
        return type(o) is type(self) and o.func == self.func

    __hash__ = None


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


class Strict(_at.BaseMetadata):
    def __init__(self, strict=True):
        self.strict = strict

    def __repr__(self):
        return f"Strict(strict={self.strict!r})"

    def __eq__(self, o):
        return isinstance(o, Strict) and o.strict == self.strict

    def __hash__(self):
        return hash(self.strict)


class AllowInfNan(_at.BaseMetadata):
    def __init__(self, allow_inf_nan=True):
        self.allow_inf_nan = allow_inf_nan

    def __repr__(self):
        return f"AllowInfNan(allow_inf_nan={self.allow_inf_nan!r})"


class StringConstraints:
    def __init__(self, *, strip_whitespace=None, to_upper=None, to_lower=None, strict=None, min_length=None, max_length=None, pattern=None, ascii_only=None):
        if ascii_only is not None:
            _refuse("StringConstraints(ascii_only=…)")
        kw = {"strict": strict, "min_length": min_length, "max_length": max_length, "strip_whitespace": strip_whitespace, "to_upper": to_upper,
              "to_lower": to_lower, "pattern": pattern}
        self.kw = {k: v for k, v in kw.items() if v is not None}

    def __repr__(self):
        names = ("strip_whitespace", "to_upper", "to_lower", "strict", "min_length", "max_length", "pattern", "ascii_only")
        return f"StringConstraints({', '.join([f'{n}={self.kw.get(n)!r}' for n in names])})"

    def __eq__(self, o):
        return isinstance(o, StringConstraints) and o.kw == self.kw

    def __hash__(self):
        return hash(tuple(self.kw.items()))


class Discriminator:
    def __init__(self, discriminator, custom_error_type=None, custom_error_message=None, custom_error_context=None):
        if custom_error_type is not None:
            _refuse("Discriminator(custom_error_type=…)")
        self.discriminator = discriminator


class Tag:
    def __init__(self, tag):
        self.tag = tag


class WithJsonSchema:
    def __init__(self, json_schema, mode=None):
        if mode is not None:
            _refuse("WithJsonSchema(mode=…)")
        self.json_schema = json_schema


# ---------------------------------------------------------------- schema generation
_SIMPLE = {int: "int", str: "str", bool: "bool", float: "float", bytes: "bytes", type(None): "none", object: "any"}
_NAMED = {"datetime.datetime": "datetime", "datetime.date": "date", "datetime.time": "time", "datetime.timedelta": "timedelta", "decimal.Decimal": "decimal"}


_NUMERIC = ("gt", "ge", "lt", "le")
_SIZED = ("str", "bytes", "list", "set", "frozenset", "tuple", "dict", "deque", "ordered-dict", "sequence")
_ALLOWED = {**dict.fromkeys(_NUMERIC, ("int", "float", "decimal", "date", "datetime", "time", "timedelta")), "multiple_of": ("int", "float", "decimal"),
            **dict.fromkeys(("min_length", "max_length"), _SIZED), "allow_inf_nan": ("float", "decimal"), "max_digits": ("decimal",),
            "decimal_places": ("decimal",), "union_mode": ("union",), **dict.fromkeys(("pattern", "strip_whitespace", "to_lower", "to_upper",
                                                                                      "coerce_numbers_to_str"), ("str",)),
            "strict": _SIZED + ("int", "float", "bool", "decimal", "date", "datetime", "time", "timedelta", "enum", "uuid", "model", "typed-dict", "union",
                                "any", "none", "literal", "is-instance", "callable", "dataclass")}


def _constrain(s, c):
    """Apply constraints to a schema: its own, when its type has them, else a check of what it gives."""
    if s["type"] in ("nullable", "default"):
        return {**s, "schema": _constrain(s["schema"], c)}
    for k, v in c.items():
        t = s["type"]
        if k == "strict" and t.startswith("function-") and "schema" in s:
            s = {**s, "schema": _constrain(s["schema"], {k: v})}
        elif k == "strict" and t in ("model", "typed-dict", "union", "dataclass") and v:
            _refuse(f"Strict on a {t}")
        elif t in _ALLOWED[k]:
            s = {**s, "mode" if k == "union_mode" else k: v}
        elif k == "pattern":
            s = core_schema.no_info_after_validator_function(_matching(v), s)
        elif _ALLOWED[k] == ("str",):
            s = core_schema.chain_schema([s, {"type": "str", k: v}])
        elif k in ("min_length", "max_length"):
            s = core_schema.no_info_after_validator_function(_length({k: v}, t), s)
        elif k in _NUMERIC or k == "multiple_of":
            s = core_schema.no_info_after_validator_function(_compare({k: v}, k), s)
        else:
            raise RuntimeError(f"Unable to apply constraint {k!r} to schema of type {t!r}")
    return s


def _length(c, t):
    def f(v):
        try:
            n = len(v)
        except TypeError:
            raise TypeError(f"Unable to apply constraint '{next(iter(c))}' to supplied value {v}") from None
        _core._len_check(c, "Value", v, n)
        return v
    f.__name__ = f"{next(iter(c))}_validator"
    f.constraint = True
    return f


def _matching(p):
    g = _core.compile({"type": "str", "pattern": p})

    def f(v):
        if not isinstance(v, str):
            raise TypeError(f"Unable to apply constraint 'pattern' to supplied value {v}")
        g(v, State())
        return v
    return f


def _compare(c, k):
    checks = _core._num_checks(c)

    def f(v):
        try:
            return _core._check(v, checks, v)
        except TypeError:
            raise TypeError(f"Unable to apply constraint '{k}' to supplied value {v}") from None
    f.__name__ = {"gt": "greater_than", "ge": "greater_than_or_equal", "lt": "less_than", "le": "less_than_or_equal"}.get(k, k) + "_validator"
    f.constraint = True
    return f


def _function(m, **kw):
    """The schema of a Before-, After-, Plain- or WrapValidator."""
    kind = {BeforeValidator: "before", AfterValidator: "after", PlainValidator: "plain", WrapValidator: "wrap"}[type(m)]
    return core_schema._mk("function-" + kind, function=m.func, info=_nargs(m.func) > (2 if kind == "wrap" else 1), **({} if kind == "plain" else kw))


def _apply_meta(s, m):
    if isinstance(m, FieldInfo):
        for x in m.metadata:
            s = _apply_meta(s, x)
        about = {k: m._given[k] for k in ("title", "description", "examples", "deprecated", "json_schema_extra") if k in m._given}
        return {**s, "about": {**s.get("about", {}), **about}} if about else s
    if isinstance(m, _FnMarker):
        return _function(m, schema=s)
    if isinstance(m, PlainSerializer):
        w = isinstance(m, WrapSerializer)
        return {**s, "serialization": {"type": "function-wrap" if w else "function-plain", "function": m.func, "when_used": m.when_used,
                                       "info": _nargs(m.func) > 1 + w}}
    if isinstance(m, StringConstraints):
        return _constrain(s, m.kw)
    if isinstance(m, SkipValidation):
        return {"type": "any"}
    if isinstance(m, WithJsonSchema):
        return {**s, "js": m.json_schema}
    if isinstance(m, _General):
        return _constrain(s, m.__dict__)
    if isinstance(m, _at.GroupedMetadata):
        for x in m:
            s = _apply_meta(s, x)
        return s
    if isinstance(m, (_at.Predicate, _at.Not)):
        def test(v):
            if not m(v):
                raise PydanticCustomError("not_operation_failed" if isinstance(m, _at.Not) else "predicate_failed",
                                          f"{type(m).__name__} '{getattr(m.func, '__qualname__', repr(m.func))}' failed")
            return v
        return core_schema.no_info_after_validator_function(test, s)
    if isinstance(m, _at.Timezone):
        _refuse("annotated_types.Timezone")
    if hasattr(m, "__get_pydantic_json_schema__"):
        _refuse("__get_pydantic_json_schema__")
    k = next((k for k, c in _META.items() if type(m) is {"strict": Strict, "allow_inf_nan": AllowInfNan}.get(k, c)), None)
    return _constrain(s, {k: getattr(m, k)}) if k else s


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

    def __getattr__(self, n):
        _refuse(f"GetCoreSchemaHandler.{n}")


def _discriminated(s, d):
    if s["type"] == "nullable":
        return {**s, "schema": _discriminated(s["schema"], d)}
    if s["type"] != "union":
        raise TypeError("`discriminator` can only be used with `Union` type with more than one variant")
    if callable(d) and not isinstance(d, str):
        if not all(isinstance(c, tuple) for c in s["choices"]):
            raise PydanticUserError("`Tag` not provided for a choice used with `Discriminator`", code="callable-discriminator-no-tag")
        return core_schema.tagged_union_schema({c[1]: c[0] for c in s["choices"]}, d)
    ch, keys = {}, {d: None}
    for c in s["choices"]:
        c = c[0] if isinstance(c, tuple) else c
        if c["type"] != "model" or issubclass(c["cls"], RootModel):
            _refuse(f"a discriminator between other things than models ({c['type']})")
        m = c["cls"]
        if not m.__pydantic_complete__:
            _refuse("a discriminator between models that are not complete")
        if d not in m.model_fields:
            raise PydanticUserError(f"Model {m.__name__!r} needs a discriminator field for key {d!r}", code="discriminator-no-field")
        slot = next(x for x in m.__pydantic_slots__ if x.name == d)
        keys.update(dict.fromkeys(slot.keys))
        t = m.model_fields[d].annotation
        if _t.get_origin(t) is not _t.Literal:
            raise PydanticUserError(f"Model {m.__name__!r} needs field {d!r} to be of type `Literal`", code="discriminator-needs-literal")
        for v in _t.get_args(t):
            if v in ch and ch[v]["cls"] is not m:
                raise TypeError(f"Value {v!r} for discriminator {d!r} mapped to multiple choices")
            ch[v] = c
    return core_schema.tagged_union_schema(ch, d, keys=tuple(keys))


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
                fn = (lambda f, d, m: lambda src: _apply_meta(_discriminated(f(src), d.discriminator if isinstance(d, Discriminator) else d), m))(fn, d, m)
            elif isinstance(m, Json):
                fn = (lambda f: lambda src: {"type": "json", "schema": f(src)})(fn)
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
    if not isinstance(t, type):
        if isinstance(t, _t._SpecialForm):
            _refuse(f"the type {t!r}")
        raise PydanticSchemaGenerationError(f"Unable to generate pydantic-core schema for {t!r}. {_UNABLE}", code="schema-for-unknown-type")
    if t is not skip:
        f = getattr(t, "__get_pydantic_core_schema__", None)
        if f is not None:
            return f(t, _Handler(cfg, ns, own=t))
    if isinstance(t, ModelMetaclass):
        return {"type": "model", "cls": t}
    if issubclass(t, _enum.Enum):
        if not list(t):
            return {"type": "is-instance", "cls": t}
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
        return {"type": "type"}
    if n == "uuid.UUID":
        return {"type": "uuid"}
    if n == "pathlib.Path" or t.__module__ == "ipaddress":
        path = n == "pathlib.Path"
        code = "path" if path else {"IPv4Address": "ip_v4_address", "IPv6Address": "ip_v6_address"}.get(t.__name__)
        if code is None:
            _refuse(f"the type {t!r}")

        def conv(v, st):
            if isinstance(v, t):
                return v
            if st.mode != "json" and (st.strict if st.strict is not None else cfg.get("strict")):
                raise _core.bad("is_instance_of", f"Input should be an instance of {t.__name__}", v, **{"class": t.__name__})
            st.exact = min(st.exact, st.mode == "json")
            said = "path" if path else f"IPv{t.__name__[3]} address"
            if isinstance(v, str) or not path and isinstance(v, (int, bytes)):
                try:
                    return t(v)
                except ValueError:
                    raise _core.bad(code, f"Input is not a valid {said}", v) from None
            raise _core.bad("path_type" if path else code, f"Input is not a valid {said}", v)
        return {"type": "own", "function": conv, "format": "path" if path else t.__name__[:4].lower()}
    if hasattr(t, "__dataclass_fields__"):
        return _gen_dataclass(t, cfg)
    if isinstance(t, _t._TypedDictMeta):
        return _gen_typeddict(t, cfg)
    if issubclass(t, tuple) and hasattr(t, "_fields"):
        hints = _t.get_type_hints(t, include_extras=True)
        return {"type": "named-tuple", "cls": t, "members": [(f, _gen(hints.get(f, _t.Any), cfg, _names(t))) for f in t._fields]}
    if t in _GENERIC:
        return {"type": _GENERIC[t]}
    if n in _KNOWN or issubclass(t, _KNOWN_BASES):
        _refuse(f"the type {t!r}")
    if cfg.get("arbitrary_types_allowed"):
        return {"type": "is-instance", "cls": t}
    raise PydanticSchemaGenerationError(f"Unable to generate pydantic-core schema for {t!r}. {_UNABLE}", code="schema-for-unknown-type")


_UNABLE = """Set `arbitrary_types_allowed=True` in the model_config to ignore this error or implement `__get_pydantic_core_schema__` on your type to fully support it.

If you got this error by calling handler(<some type>) within `__get_pydantic_core_schema__` then you likely need to call `handler.generate_schema(<some type>)` since we do not call `__get_pydantic_core_schema__` on `<some type>` otherwise to avoid infinite recursion."""

# types of the library and the schemas for them; those that pydantic knows and that are not supported here
_GENERIC = {list: "list", set: "set", frozenset: "frozenset", _abc.Sequence: "sequence", _abc.MutableSequence: "list", _abc.Set: "frozenset", _abc.MutableSet: "set",
            _abc.Mapping: "dict", _abc.MutableMapping: "dict", dict: "dict", _coll.deque: "deque", _coll.OrderedDict: "ordered-dict"}
_KNOWN = {"collections.Counter", "collections.defaultdict", "collections.abc.Iterable", "collections.abc.Generator", "collections.abc.Hashable", "builtins.complex",
          "fractions.Fraction", "re.Pattern", "zoneinfo.ZoneInfo", "os.PathLike", "types.MappingProxyType"}
_KNOWN_BASES = (__import__("pathlib").PurePath, _t.ForwardRef)


def _names(t):
    """Where to look for the names in the annotations of the class `t`."""
    return {"g": getattr(_sys.modules.get(t.__module__), "__dict__", {}), "l": {}}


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
    if o is tuple and not args:
        return core_schema.tuple_schema([])
    if not args:
        return g(o)
    if o in _GENERIC:
        k = _GENERIC[o]
        if k in ("dict", "ordered-dict"):
            return {"type": k, "keys_schema": g(args[0]), "values_schema": g(args[1])}
        return {"type": k, "items_schema": g(args[0])}
    if o is tuple:
        if any(isinstance(a, _t._UnpackGenericAlias) or getattr(a, "__unpacked__", False) for a in args):
            _refuse(f"the type {t!r}")
        if len(args) == 2 and args[1] is ...:
            return core_schema.tuple_variable_schema(g(args[0]))
        return core_schema.tuple_schema([g(a) for a in args] if args != ((),) else [])
    if o is type:
        a = args[0]
        if a is _t.Any:
            return {"type": "type"}
        if not isinstance(a, type) or isinstance(a, _types.GenericAlias):
            _refuse(f"the type {t!r}")
        return {"type": "is-subclass", "cls": a}
    if o is _abc.Callable:
        return {"type": "callable"}
    if f"{o.__module__}.{o.__qualname__}" in _KNOWN:
        _refuse(f"the type {t!r}")
    f = getattr(o, "__get_pydantic_core_schema__", None)
    if f is not None and not isinstance(o, ModelMetaclass):
        return f(t, _Handler(cfg, ns, own=o))
    if isinstance(o, type) and (hasattr(o, "__dataclass_fields__") or isinstance(o, _t._TypedDictMeta) or issubclass(o, tuple)):
        _refuse(f"the type {t!r}")
    if cfg.get("arbitrary_types_allowed") and isinstance(o, type):
        return {"type": "is-instance", "cls": o}
    return g(o)


def _gen_dataclass(t, cfg):
    import dataclasses
    if "__pydantic_fields__" in t.__dict__:
        return {"type": "dataclass", "cls": t, "members": t.__pydantic_members__, "cfg": t.__pydantic_config__}
    cfg = _config(getattr(t, "__pydantic_config__", None))
    if any(f._field_type is dataclasses._FIELD_INITVAR for f in t.__dataclass_fields__.values()):
        _refuse("dataclasses with an InitVar")
    s = {"type": "dataclass", "cls": t, "cfg": cfg, "members": []}
    if t in _open:
        return {"type": "later", "of": _open[t], "cls": t}
    _open[t] = s
    try:
        hints = _t.get_type_hints(t, include_extras=True)
        for f in dataclasses.fields(t):
            if isinstance(f.default, FieldInfo) or isinstance(f.default_factory, FieldInfo):
                _refuse("Field(…) as a default in a dataclass of the library")
            s["members"].append((f.name, _gen(hints[f.name], cfg, {}), f.init and f.default is dataclasses.MISSING and f.default_factory is dataclasses.MISSING) +
                                (() if f.init else (False,)))
    finally:
        del _open[t]
    return s


_open = {}  # classes whose schema is being made, for those that contain themselves


def _gen_typeddict(t, cfg):
    cfg = _config(getattr(t, "__pydantic_config__", None))
    if t in _open:
        return {"type": "later", "of": _open[t], "cls": t}
    s = {"type": "typed-dict", "cls": t, "cfg": cfg, "members": []}
    _open[t] = s
    try:
        for n, h in _t.get_type_hints(t, include_extras=True).items():
            q = h
            while isinstance(q, _ALIAS + (_t._AnnotatedAlias,)):
                if isinstance(q, _t._AnnotatedAlias) and any(isinstance(m, FieldInfo) and set(m._given) - {"title", "description"} for m in q.__metadata__):
                    _refuse("Field(…) in a TypedDict, with more than constraints and descriptions")
                q = q.__origin__ if isinstance(q, _t._AnnotatedAlias) else q.__args__[0] if isinstance(q.__origin__, _t._SpecialForm) and q.__origin__._name in (
                    "Required", "NotRequired", "ReadOnly") else None
            s["members"].append((n, _gen(h, cfg, {}), n in t.__required_keys__))
    finally:
        del _open[t]
    return s


# ---------------------------------------------------------------- models
_IGNORED = (_types.FunctionType, property, classmethod, staticmethod, type, _Computed, _ft.cached_property, _ft.singledispatchmethod)


class _Slot:
    """Compiled field: alias keys, validator, serialiser."""
    __slots__ = ("name", "info", "keys", "loc", "out", "make", "schema", "validate", "ser")


def _maker(fi):
    """What gives the default of a field from the data validated before it; None for a field that must be given."""
    f, d = fi.default_factory, fi.default
    if f is not None:
        return f if fi.default_factory_takes_validated_data else lambda data: f()
    if d is PydanticUndefined:
        return None
    try:
        hash(d)
    except TypeError:
        if type(d) in (list, dict, set) and not d:
            return lambda data: d.copy()
        import copy
        return lambda data: copy.deepcopy(d)
    return lambda data: d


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
        cfg.update({k: kw.pop(k) for k in list(kw) if k in _CONFIG_KEYS or k in _CONFIG_USUAL})
        ns["model_config"] = cfg
        _config(cfg)
        if any(k in ns for k in ("__get_pydantic_json_schema__", "__pydantic_on_complete__")):
            _refuse("a model with its own __get_pydantic_json_schema__ or __pydantic_on_complete__")
        ignored = tuple(cfg.get("ignored_types") or ())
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
                if not n.startswith("_"):
                    raise PydanticUserError(f"Private attributes must not use valid field names; use sunder names, e.g. '_{n}' instead of '{n}'.", code=None)
                priv[n] = v
                del ns[n]
            elif isinstance(v, (_Deco,) + _IGNORED + ignored) and not (n in ann and isinstance(v, type)) or n in ann and _is_classvar(ann[n]):
                continue
            elif n.startswith("_"):
                if isinstance(v, FieldInfo):
                    raise PydanticUserError(f"Fields must not use names with leading underscores; e.g., use {n.lstrip('_')!r} instead of {n!r}.", code=None)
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
                                            "including overrides, require a type annotation.", code="model-field-overridden")
                raise PydanticUserError(f"A non-annotated attribute was detected: `{n} = {v!r}`. All model fields require a type annotation; if `{n}` is "
                                        "not meant to be a field, you may be able to resolve this error by annotating it as a `ClassVar` or updating "
                                        "`model_config['ignored_types']`.", code="model-field-missing-annotation")
        if "__pydantic_extra__" in ann:
            _refuse("a type for extra fields")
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

    @property
    def __signature__(cls):
        import inspect
        if cls.__init__ is not BaseModel.__init__ and cls.__init__ is not RootModel.__init__:
            _refuse("the signature of a model with its own __init__")
        if not cls.__pydantic_complete__:
            raise AttributeError("__signature__")
        ps = []
        for n, f in cls.model_fields.items():
            a = f.alias if isinstance(f.alias, str) and f.alias.isidentifier() else n
            t = _t.Annotated[(f.annotation, *f.metadata)] if f.metadata else f.annotation
            d = inspect.Parameter.empty if f.is_required() else _Factory() if f.default_factory is not None else f.default
            ps.append(inspect.Parameter(a, inspect.Parameter.KEYWORD_ONLY if not issubclass(cls, RootModel) else inspect.Parameter.POSITIONAL_OR_KEYWORD,
                                        annotation=t, default=d))
        if cls.model_config.get("extra") == "allow":
            ps.append(inspect.Parameter("extra_data", inspect.Parameter.VAR_KEYWORD, annotation=_t.Any))
        return inspect.Signature(ps, return_annotation=None)


class _Factory:
    def __repr__(self):
        return "<factory>"


class _Pending(dict):
    """`model_fields` of a class whose annotations cannot be resolved yet."""

    def __init__(self, cls):
        self._cls = cls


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
                fields[n] = _field_from(t, fi) if isinstance(t, _t._AnnotatedAlias) else _copy_field(fi, annotation=t)
    cls.__class_vars__ = cvars
    decos = cls.__pydantic_decorators__
    fvs = [(k, d) for k, d in decos.items() if d.kind == "fv"]
    fss = [(k, d) for k, d in decos.items() if d.kind == "fs"]
    for k, d in fvs:
        for f in d.info["fields"]:
            if f != "*" and f not in fields and d.info["check"]:
                raise PydanticUserError(f"Decorators defined with incorrect fields: {cls.__module__}.{cls.__name__}:{id(cls)}.{k} (use check_fields=False "
                                        "if you're inheriting from the model and intended this)", code="decorator-missing-field")
    slots = []
    gen = cfg.get("alias_generator")
    for n, fi in fields.items():
        s = _Slot()
        if gen is not None and (fi.alias_priority is None or fi.alias_priority == 1):
            fi = fields[n] = _copy_field(fi)
            a = v = o = None
            if hasattr(gen, "generate_aliases"):
                a, v, o = gen.generate_aliases(n)
            else:
                a = gen(n)
                if not isinstance(a, str):
                    raise TypeError(f"alias_generator {gen} must return str, not {a.__class__}")
            given = {"alias": a, "validation_alias": v or a, "serialization_alias": o or a,
                     "alias_priority": 2 if fi.alias_priority is None and any(fi._given.get(k) is not None for k in ("alias", "validation_alias", "serialization_alias")) else 1}
            fi._set({**fi._given, **{k: x for k, x in given.items() if x is not None and (fi.alias_priority == 1 or fi._given.get(k) is None)}})
        s.name, s.info = n, fi
        va = fi.validation_alias
        by_name = cfg.get("populate_by_name") or cfg.get("validate_by_name")
        s.keys = _alias_keys(va, n) if va is not None and cfg.get("validate_by_alias") is not False else (n,)
        s.loc = s.keys[0] if cfg.get("loc_by_alias", True) else n
        if va is not None and by_name and n not in s.keys:
            s.keys = s.keys + (n,)
        s.out = fi.serialization_alias or n
        s.make = _maker(fi)
        sch = _gen(fi.annotation if not fi.metadata else _t.Annotated[(fi.annotation, *fi.metadata)], cfg, ns)
        if fi.discriminator and sch["type"] != "tagged-union" and not (sch["type"] == "nullable" and sch["schema"]["type"] == "tagged-union"):
            sch = _discriminated(sch, fi.discriminator.discriminator if isinstance(fi.discriminator, Discriminator) else fi.discriminator)
        for k, d in fvs:
            if n in d.info["fields"] or "*" in d.info["fields"]:
                w = d.wrapped
                bound = _types.MethodType(w.__func__, cls) if isinstance(w, classmethod) else _fn(w)
                mode = d.info["mode"]
                info = _nargs(w) > (2 if mode == "wrap" else 1)
                sch = core_schema._mk("function-" + mode, function=bound, info=info, field_name=n, **({} if mode == "plain" else {"schema": sch}))
        s.schema = sch
        s.validate = _core.compile(sch, {"title": cls.__name__, **cfg})
        s.ser = _core.serializer(sch)
        for k, d in fss:
            if n in d.info["fields"] or "*" in d.info["fields"]:
                s.ser = _field_ser(d, s.ser)
                s.schema = {**sch, "serialization": {"type": "function-plain", "own": True}}
        slots.append(s)
    for c in list(cls.model_computed_fields):
        o = cls.model_computed_fields[c]
        if gen is not None and o.alias is None:
            a = gen.generate_aliases(c) if hasattr(gen, "generate_aliases") else (None, None, gen(c))
            cls.model_computed_fields[c] = _Computed(o.prop, a[2] or a[0], o.repr, o.title, o.description)
    for k, d in fss:
        if any(f in cls.model_computed_fields for f in d.info["fields"]):
            _refuse("a serializer for a computed field")
    cls.__pydantic_slots__ = slots
    cls.__pydantic_mv__ = [[d for d in decos.values() if d.kind == "mv" and d.info["mode"] == m] for m in ("before", "wrap", "after")]
    # in a tuple: as an attribute of the class it would give the function
    cls.__pydantic_ms__ = next(((d,) for d in reversed(list(decos.values())) if d.kind == "ms"), None)
    cls.model_fields = fields
    cls.__pydantic_complete__ = True


def _copy_field(fi, annotation=None):
    import copy
    fi = copy.copy(fi)
    fi.metadata = list(fi.metadata)
    if annotation is not None:
        fi.annotation = annotation
    return fi


def _field_ser(d, inner):
    static = isinstance(d.wrapped, staticmethod)
    fn = _fn(d.wrapped)
    if isinstance(d.wrapped, classmethod):
        _refuse("a serializer that is a class method")
    wrap = d.info["mode"] == "wrap"
    n = _nargs(d.wrapped) - (0 if static else 1)
    inner = inner or _core.infer
    when = d.info["when"]

    def f(v, st, inc=None, exc=None, obj=None):
        if not _core.used(when, v, st):
            return inner(v, st, inc, exc)
        args = (v,) if static else (obj, v)
        if wrap:
            args += (lambda x, i=None: inner(x, st, inc, exc),)
        if n > 1 + wrap:
            args += (st,)
        return _core.infer(_core.serialized(fn, args), st)
    f.takes_obj = True
    return f


class AliasPath:
    def __init__(self, first_arg, *args):
        self.path = [first_arg, *args]

    def __repr__(self):
        return f"AliasPath(path={self.path!r})"

    def __eq__(self, o):
        return isinstance(o, AliasPath) and o.path == self.path


class AliasChoices:
    def __init__(self, first_choice, *choices):
        self.choices = [first_choice, *choices]

    def __repr__(self):
        return f"AliasChoices(choices={self.choices!r})"

    def __eq__(self, o):
        return isinstance(o, AliasChoices) and o.choices == self.choices


class AliasGenerator:
    def __init__(self, alias=None, validation_alias=None, serialization_alias=None):
        self.a, self.v, self.s = alias, validation_alias, serialization_alias

    def generate_aliases(self, n):
        return self.a(n) if self.a else None, self.v(n) if self.v else None, self.s(n) if self.s else None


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
                    if isinstance(v, str):
                        raise KeyError
                    v = v[p]
                return v, k
            except (KeyError, IndexError, TypeError):
                continue
        if k in data:
            return data[k], k
    return PydanticUndefined, None


_setattr = object.__setattr__
_getattr = object.__getattribute__


def _ready(cls):
    if not cls.__pydantic_complete__:
        try:
            _complete(cls)
        except NameError as e:
            raise PydanticUserError(f"`{cls.__name__}` is not fully defined; you should define `{str(e).split(chr(39))[1]}`, then call "
                                    f"`{cls.__name__}.model_rebuild()`.", code="class-not-fully-defined") from None


def _place(loc, errs):
    if isinstance(loc, AliasPath):
        for p in reversed(loc.path):
            errs = _core.at(p, errs)
        return errs
    return _core.at(loc, errs)


def _validate_fields(cls, self, data, st):
    """Fill `self` from the mapping `data`."""
    cfg = cls.model_config
    out = {}
    done = set()
    errs = []
    known = 0
    by_alias = cfg.get("loc_by_alias", True)
    for s in cls.__pydantic_slots__:
        n = s.name
        v, key = _lookup(data, s.keys)
        if key is None:
            if s.make is None:
                errs += _place(s.loc, [{"type": "missing", "loc": (), "msg": "Field required", "input": data}])
                continue
            fi = s.info
            if errs and fi.default_factory_takes_validated_data:
                errs += _place(s.loc, [{"type": "default_factory_not_called", "loc": (), "input": data,
                                        "msg": "The default factory uses validated data, but at least one validation error occurred"}])
                continue
            v = s.make(out)
            if fi.validate_default or (fi.validate_default is None and cfg.get("validate_default")):
                try:
                    v = _with_data(s, v, st, out)
                except Invalid as e:
                    errs += _place(n, e.errs)
                    continue
            out[n] = v
            continue
        known += 1
        try:
            out[n] = _with_data(s, v, st, out)
            done.add(n)
        except PydanticUseDefault:
            if s.make is None:
                _refuse("PydanticUseDefault for a field without a default")
            out[n] = s.make(out)
        except PydanticOmit:
            _refuse("PydanticOmit for a field")
        except Invalid as e:
            errs += _place(key if by_alias else n, e.errs)
    extra = cfg.get("extra")
    ext = None
    if extra == "allow" or extra == "forbid" and known < len(data):
        names = {k for s in cls.__pydantic_slots__ for k in s.keys if isinstance(k, str)} | {
            k.path[0] for s in cls.__pydantic_slots__ for k in s.keys if isinstance(k, AliasPath)}
        ext = {k: v for k, v in data.items() if k not in names}
        for k in ext:
            if not isinstance(k, str):
                errs.append({"type": "invalid_key", "loc": (str(k),), "msg": "Keys should be strings", "input": k})
            elif extra == "forbid":
                errs.append({"type": "extra_forbidden", "loc": (k,), "msg": "Extra inputs are not permitted", "input": ext[k]})
    if errs:
        raise Invalid(errs)
    st.count = (st.count or 0) + len(done)
    self.__dict__.update(out)
    if ext is not None:
        done |= set(ext)
    _setattr(self, "__pydantic_fields_set__", done)
    _setattr(self, "__pydantic_extra__", ext)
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
        origin = cls.__pydantic_generic_metadata__["origin"]
        if origin is not None and self is None and isinstance(data, origin) and st.mode != "json":
            if st.strict or cls.model_config.get("strict") or cls.model_config.get("extra") in ("allow", "forbid"):
                _refuse(f"an instance of {type(data).__name__} for {cls.__name__}, in strict mode or with extra fields")
            data = {s.keys[0]: data.__dict__[s.name] for s in cls.__pydantic_slots__ if s.name in data.__pydantic_fields_set__ and s.name in data.__dict__}
        for d in reversed(before):
            w = d.wrapped
            fn = _types.MethodType(w.__func__, cls) if isinstance(w, classmethod) else _fn(w)
            data = _core.user(fn, (data, ValidationInfo(st)) if _nargs(w) > 1 else (data,), data)
        if not isinstance(data, _abc.Mapping):
            if (cls.model_config.get("from_attributes") if st.attrs is None else st.attrs) and st.mode != "json" and (
                    type(data).__module__ not in ("builtins", "datetime", "collections")):
                if any(isinstance(k, AliasPath) for s in cls.__pydantic_slots__ for k in s.keys):
                    _refuse("from_attributes with an AliasPath")
                data = {k: getattr(data, k) for s in cls.__pydantic_slots__ for k in s.keys if hasattr(data, k)}
                if cls.model_config.get("extra") in ("allow", "forbid"):
                    _refuse(f"from_attributes with extra={cls.model_config['extra']!r}")
            else:
                if (cls.model_config.get("from_attributes") if st.attrs is None else st.attrs) and st.mode != "json":
                    raise _core.bad("model_attributes_type", "Input should be a valid dictionary or object to extract fields from", data)
                raise _core.bad("model_type", "Input should be an object" if st.mode == "json" else
                                f"Input should be a valid dictionary or instance of {cls.__name__}", data, class_name=cls.__name__)
        obj = self if self is not None else cls.__new__(cls)
        _validate_fields(cls, obj, data, st)
        _init_private(cls, obj)
        if cls.model_post_init is not BaseModel.model_post_init:
            _core.user(cls.model_post_init, (obj, st.context), data)
        return obj
    f = run
    for d in wrap:
        f = _wrap_model(cls, d, f, st)
    r = f(data)
    for d in after:
        fn = _fn(d.wrapped)
        r = _core.user(fn, (r, ValidationInfo(st)) if fn.__code__.co_argcount > 1 else (r,), data)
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
    ps = cls.__private_attributes__
    if not ps:
        _setattr(obj, "__pydantic_private__", None)
        return
    _setattr(obj, "__pydantic_private__", {n: v for n, p in ps.items() if (v := p.get_default()) is not PydanticUndefined})


def _instantiated():
    return PydanticUserError("Pydantic models should inherit from BaseModel, BaseModel cannot be instantiated directly", code="base-model-instantiated")


_generic_cache = {}


class BaseModel(metaclass=ModelMetaclass):
    _pydantic_root_ = True
    __slots__ = ("__dict__", "__pydantic_fields_set__", "__pydantic_extra__", "__pydantic_private__")
    model_config = {}

    def __init__(self, /, **data):
        cls = type(self)
        if not cls.__pydantic_complete__:
            _ready(cls)
        if cls is BaseModel:
            raise _instantiated()
        try:
            r = _build(cls, self, data, _DataState())
        except Invalid as e:
            errs = e.errs
        else:
            if r is not self:
                _refuse("a model validator that gives another object when the model is called")
            return
        raise ValidationError(cls.model_config.get("title") or cls.__name__, errs)

    @classmethod
    def __pydantic_validate__(cls, v, st):
        done = None
        if isinstance(v, cls):
            if cls.model_config.get("revalidate_instances", "never") == "never":
                return _build(cls, None, v, _DataState(st.strict, st.mode, st.context, st.attrs)) if cls.__pydantic_mv__[1] or cls.__pydantic_mv__[2] else v
            if v.__pydantic_extra__ or v.__pydantic_private__:
                _refuse("revalidate_instances='always' with extra values or private attributes")
            done = v.__pydantic_fields_set__
            v = {next((k for k in s.keys if isinstance(k, str)), s.name): v.__dict__[s.name] for s in cls.__pydantic_slots__ if s.name in v.__dict__}
        if not cls.__pydantic_complete__:
            _ready(cls)
        if cls.__init__ is not BaseModel.__init__ and isinstance(v, dict):
            st.exact = 0
            return _core.user(lambda: cls(**v), (), v)
        s2 = _DataState(st.strict, st.mode, st.context, st.attrs)
        r = _build(cls, None, v, s2)
        if done is not None:
            _setattr(r, "__pydantic_fields_set__", set(done))
        st.exact = min(st.exact, s2.exact, 1)
        if s2.count is not None:
            st.count = (st.count or 0) + s2.count
        return r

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
            name = cls.model_parametrized_name(params)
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
    def model_validate(cls, obj, *, strict=None, extra=None, from_attributes=None, context=None, by_alias=None, by_name=None):
        if cls is BaseModel:
            raise _instantiated()
        _core._refuse("model_validate", {"extra": extra, "by_alias": by_alias or None, "by_name": by_name})
        return cls._run(obj, State(strict, "python", context, from_attributes))

    @classmethod
    def model_validate_json(cls, json_data, *, strict=None, extra=None, context=None, by_alias=None, by_name=None):
        _core._refuse("model_validate_json", {"extra": extra, "by_alias": by_alias or None, "by_name": by_name})
        try:
            v = _core.parse_json(json_data)
        except Invalid as e:
            errs = e.errs
        else:
            return cls._run(v, State(strict, "json", context))
        raise ValidationError(cls.model_config.get("title") or cls.__name__, errs)

    @classmethod
    def model_validate_strings(cls, obj, *, strict=None, context=None, **kw):
        _refuse("model_validate_strings")

    @classmethod
    def model_construct(cls, _fields_set=None, **values):
        _ready(cls)
        if any(isinstance(k, AliasPath) for s in cls.__pydantic_slots__ for k in s.keys):
            _refuse("model_construct with an AliasPath")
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
        _setattr(m, "__pydantic_fields_set__", done if _fields_set is None else _fields_set)
        names = {k for s in cls.__pydantic_slots__ for k in s.keys + (s.name,)}
        _setattr(m, "__pydantic_extra__", {k: v for k, v in values.items() if k not in names} if cls.model_config.get("extra") == "allow" else None)
        _init_private(cls, m)
        if cls.model_post_init is not BaseModel.model_post_init:
            m.model_post_init(None)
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
        if name[:2] != "__":
            cls = type(self)
            if name in cls.__private_attributes__:
                p = self.__pydantic_private__
                if p is not None and name in p:
                    return p[name]
            else:
                try:
                    e = _getattr(self, "__pydantic_extra__")
                except AttributeError:
                    e = None
                if e and name in e:
                    return e[name]
        raise AttributeError(f"{type(self).__name__!r} object has no attribute {name!r}")

    def __setattr__(self, name, value):
        cls = type(self)
        if name.startswith("_"):
            if name in cls.__private_attributes__ and self.__pydantic_private__ is not None:
                self.__pydantic_private__[name] = value
            else:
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
            if isinstance(a, _Computed):
                a = a.prop
            if isinstance(a, property):
                a.__set__(self, value)
                return
            if isinstance(a, _ft.cached_property):
                self.__dict__[name] = value
                return
            if cfg.get("extra") != "allow":
                if cfg.get("validate_assignment"):
                    raise ValidationError(cls.__name__, [{"type": "no_such_attribute", "loc": (name,), "msg": f"Object has no attribute '{name}'", "input": value,
                                                          "ctx": {"attribute": name}}])
                raise ValueError(f'"{cls.__name__}" object has no field "{name}"')
            if cfg.get("validate_assignment"):
                _refuse("validate_assignment of a value that is not a field")
            self.__pydantic_extra__[name] = value
            self.__pydantic_fields_set__.add(name)
            return
        if cfg.get("validate_assignment"):
            if cls.__pydantic_mv__[0] or cls.__pydantic_mv__[1]:
                _refuse("validate_assignment with a model validator in mode 'before' or 'wrap'")
            if self.__pydantic_extra__ and any(k in cls.model_fields for k in self.__pydantic_extra__):
                _refuse("validate_assignment of a model with an extra value that has the name of a field")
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
                    _core.user(_fn(d.wrapped), (self,) if _nargs(d.wrapped) < 2 else (self, ValidationInfo(st)), value)
            except Invalid as e:
                self.__dict__[name] = old
                raise ValidationError(cls.__name__, e.errs) from None
        else:
            self.__dict__[name] = value
        self.__pydantic_fields_set__.add(name)

    def __delattr__(self, name):
        cls = type(self)
        if name in cls.__private_attributes__:
            if self.__pydantic_private__ is None or name not in self.__pydantic_private__:
                raise AttributeError(f"{cls.__name__!r} object has no attribute {name!r}")
            del self.__pydantic_private__[name]
            return
        f = cls.model_fields.get(name)
        if cls.model_config.get("frozen") or f is not None and f.frozen:
            i = cls.model_config.get("frozen")
            raise ValidationError(cls.__name__, [{"type": "frozen_instance" if i else "frozen_field", "loc": (name,),
                                                  "msg": "Instance is frozen" if i else "Field is frozen", "input": None}])
        if self.__pydantic_extra__ and name in self.__pydantic_extra__:
            del self.__pydantic_extra__[name]
            return
        object.__delattr__(self, name)

    @property
    def model_fields_set(self):
        return self.__pydantic_fields_set__

    @property
    def model_extra(self):
        return self.__pydantic_extra__

    def __iter__(self):
        yield from [(k, v) for k, v in self.__dict__.items() if not k.startswith("_")]
        if self.__pydantic_extra__:
            yield from self.__pydantic_extra__.items()

    def __eq__(self, other):
        if not isinstance(other, BaseModel):
            return NotImplemented
        cls = type(self)
        a = cls.__pydantic_generic_metadata__["origin"] or cls
        b = type(other).__pydantic_generic_metadata__["origin"] or type(other)
        if a is not b:
            return False
        x, y = self.__dict__, other.__dict__
        if x != y:
            z = object()
            for k in cls.model_fields:
                if x.get(k, z) != y.get(k, z):
                    return False
        return self.__pydantic_private__ == other.__pydantic_private__ and self.__pydantic_extra__ == other.__pydantic_extra__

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
        try:
            yield from (_getattr(self, "__pydantic_extra__") or {}).items()
        except AttributeError:
            pass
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
        m.__dict__.update(self.__dict__)
        x, p = self.__pydantic_extra__, self.__pydantic_private__
        _setattr(m, "__pydantic_fields_set__", set(self.__pydantic_fields_set__))
        _setattr(m, "__pydantic_extra__", x if x is None else dict(x))
        _setattr(m, "__pydantic_private__", p if p is None else dict(p))
        return m

    def __deepcopy__(self, memo=None):
        import copy
        m = type(self).__new__(type(self))
        m.__dict__.update(copy.deepcopy(dict(self.__dict__), memo))
        _setattr(m, "__pydantic_fields_set__", set(self.__pydantic_fields_set__))
        _setattr(m, "__pydantic_extra__", copy.deepcopy(self.__pydantic_extra__, memo))
        _setattr(m, "__pydantic_private__", copy.deepcopy(self.__pydantic_private__, memo))
        return m

    def __getstate__(self):
        return {"__dict__": self.__dict__, "__pydantic_extra__": self.__pydantic_extra__, "__pydantic_fields_set__": self.__pydantic_fields_set__,
                "__pydantic_private__": self.__pydantic_private__}

    def __setstate__(self, state):
        for k, v in state.items():
            _setattr(self, k, v)

    def __replace__(self, **changes):
        return self.model_copy(update=changes)

    def model_copy(self, *, update=None, deep=False):
        m = self.__deepcopy__() if deep else self.__copy__()
        if update:
            d = m.__dict__
            if type(self).model_config.get("extra") == "allow":
                for k, v in update.items():
                    (d if k in type(self).model_fields else m.__pydantic_extra__)[k] = v
            else:
                d.update(update)
            m.__pydantic_fields_set__.update(update)
        return m

    def copy(self, *, include=None, exclude=None, update=None, deep=False):
        if include is not None or exclude is not None:
            _refuse("copy with include or exclude")
        return self.model_copy(update=update, deep=deep)

    # -- serialisation -----------------------------------------------------
    def __pydantic_serialize__(self, st, cls=None, inc=None, exc=None):
        """The data of the model, with the fields of `cls`: the class declared for the place where it stands, or that of the model."""
        cls = cls or type(self)
        ms = cls.__pydantic_ms__
        if ms is not None and _core.used(ms[0].info["when"], self, st):
            ms = ms[0]
            fn = ms.wrapped
            args = (self,)
            if ms.info["mode"] == "wrap":
                args += (lambda m, i=None: m._fields_dict(st, cls, inc, exc),)
            if fn.__code__.co_argcount > len(args):
                args += (st,)
            r = fn(*args)
            return _core.infer(r, st) if st.mode == "json" else r
        return self._fields_dict(st, cls, inc, exc)

    def _fields_dict(self, st, cls, inc, exc):
        out = {}
        d = self.__dict__
        unset = self.__pydantic_fields_set__ if st.exclude_unset else None
        for s in cls.__pydantic_slots__:
            n = s.name
            if n not in d or (inc is not None and n not in inc) or (exc is not None and _core.excluded(exc, n)) or s.info.exclude is True or (
                    unset is not None and n not in unset):
                continue
            v = d[n]
            if st.exclude_none and v is None:
                continue
            if st.exclude_defaults:
                default, make = s.info.default, s.info.default_factory
                if make is not None and not s.info.default_factory_takes_validated_data:
                    default = make()
                if default is not PydanticUndefined and v == default:
                    continue
            f = s.ser
            st.field_name = n
            if f is None:
                r = _core.infer(v, st, _core.narrow(inc, n), _core.narrow(exc, n))
            elif getattr(f, "takes_obj", False):
                r = f(v, st, _core.narrow(inc, n), _core.narrow(exc, n), self)
            else:
                r = f(v, st, _core.narrow(inc, n), _core.narrow(exc, n))
            k = s.out if st.by_alias else n
            if st.text and k in out:
                _refuse("two values of the same name in an object of JSON")
            out[k] = r
        for n, v in (self.__pydantic_extra__ or {}).items():
            if not (st.exclude_none and v is None) and (exc is None or not _core.excluded(exc, n)) and (inc is None or n in inc):
                if st.text and n in out:
                    _refuse("two values of the same name in an object of JSON")
                out[n] = _core.infer(v, st, _core.narrow(inc, n), _core.narrow(exc, n))
        if not st.round_trip:
            for n, c in cls.model_computed_fields.items():
                if (inc is None or n in inc) and (exc is None or not _core.excluded(exc, n)):
                    v = getattr(self, n)
                    if not (st.exclude_none and v is None):
                        if st.text and (c.alias if st.by_alias and c.alias else n) in out:
                            _refuse("two values of the same name in an object of JSON")
                        out[c.alias if st.by_alias and c.alias else n] = _core.infer(v, st, _core.narrow(inc, n), _core.narrow(exc, n))
        return out

    def _dump(self, mode, *, include=None, exclude=None, context=None, by_alias=None, exclude_unset=False, exclude_defaults=False,
              exclude_none=False, exclude_computed_fields=False, round_trip=False, warnings=True, fallback=None, serialize_as_any=False,
              polymorphic_serialization=None, _text=False):
        if warnings == "error" or polymorphic_serialization is not None or exclude_computed_fields:
            _refuse("model_dump with warnings='error', polymorphic_serialization or exclude_computed_fields")
        if by_alias is None:
            by_alias = type(self).model_config.get("serialize_by_alias", False)
        st = SerState(mode, by_alias, exclude_unset, exclude_defaults, exclude_none, round_trip, context, fallback, serialize_as_any)
        st.text = _text
        return self.__pydantic_serialize__(st, None, include, exclude), st

    def model_dump(self, *, mode="python", **kw):
        return self._dump(mode, **kw)[0]

    def model_dump_json(self, *, indent=None, ensure_ascii=False, **kw):
        v, st = self._dump("json", _text=True, **kw)
        return _core.dumps(v, st, indent, ensure_ascii)

    def dict(self, **kw):
        return self.model_dump(**kw)

    def json(self, **kw):
        return self.model_dump_json(**kw)

    @classmethod
    def parse_obj(cls, obj):
        return cls.model_validate(obj)

    @classmethod
    def schema(cls, by_alias=True, ref_template="#/$defs/{model}"):
        return cls.model_json_schema(by_alias, ref_template)

    @classmethod
    def model_json_schema(cls, by_alias=True, ref_template="#/$defs/{model}", schema_generator=None, mode="validation", *, union_format="any_of"):
        from pydantic.json_schema import model_json_schema, GenerateJsonSchema
        if schema_generator not in (None, GenerateJsonSchema) or union_format != "any_of":
            _refuse("model_json_schema with schema_generator or union_format")
        return model_json_schema(cls, by_alias, ref_template, mode)

    @classmethod
    def model_parametrized_name(cls, params):
        return f"{cls.__name__}[{', '.join(map(_display, params))}]"


def _frozen_hash(self):
    d = self.__dict__
    return hash((type(self),) + tuple([d[n] for n in type(self).model_fields]))


class RootModel(BaseModel, _t.Generic[_t.TypeVar("RootModelRootType")]):
    root: _t.TypeVar("RootModelRootType") = Field()

    def __init__(self, /, root=PydanticUndefined, **data):
        if root is PydanticUndefined:
            root = data if data else PydanticUndefined
        try:
            super().__init__(**({} if root is PydanticUndefined and not type(self).model_fields["root"].is_required() else {"root": root}))
        except ValidationError as e:
            errs = _unrooted(e._errs)
        else:
            return
        raise ValidationError(type(self).__name__, errs)

    @classmethod
    def __pydantic_validate__(cls, v, st):
        if isinstance(v, cls):
            return v
        if not cls.__pydantic_complete__:
            _ready(cls)
        s2 = _DataState(st.strict, st.mode, st.context, st.attrs)
        try:
            r = _build(cls, None, {"root": v}, s2)
        except Invalid as e:
            raise Invalid(_unrooted(e.errs)) from None
        st.exact = min(st.exact, s2.exact, 1)
        st.count = (st.count or 0) + 1
        return r

    def __pydantic_serialize__(self, st, cls=None, inc=None, exc=None):
        cls = cls or type(self)
        if cls.__pydantic_ms__ is not None:
            _refuse("a model_serializer on a RootModel")
        f = cls.__pydantic_slots__[0].ser
        return (f(self.root, st, inc, exc, *((self,) if getattr(f, "takes_obj", False) else ())) if f else _core.infer(self.root, st, inc, exc))

    def __repr_args__(self):
        yield "root", self.root


def _unrooted(errs):
    """Errors in the only field of a RootModel are placed where the model is."""
    for e in errs:
        if e["loc"][:1] == ("root",):
            e["loc"] = e["loc"][1:]
    return errs


_T = RootModel.__parameters__[0]
RootModel.model_fields = {"root": _field_from(_T, PydanticUndefined)}
RootModel.__pydantic_slots__[0].info = RootModel.model_fields["root"]
RootModel.__pydantic_slots__[0].make = None
RootModel.__pydantic_generic_metadata__["parameters"] = (_T,)


class TypeAdapter:
    def __init__(self, type, *, config=None, _parent_depth=2, module=None):
        f = _sys._getframe(1)
        self._type = type
        if config and isinstance(type, ModelMetaclass):
            raise PydanticUserError("Cannot use `config` when the type is a BaseModel, dataclass or TypedDict.", code="type-adapter-config-unused")
        self._cfg = _config(config)
        self.core_schema = _gen(type, self._cfg, {"g": f.f_globals, "l": f.f_locals})
        self._v = _core.compile(self.core_schema, self._cfg)
        self._s = _core.serializer(self.core_schema) or _core.infer
        self._title = self._cfg.get("title") or _core.title(self.core_schema)

    def __class_getitem__(cls, item):
        return cls

    def __repr__(self):
        return f"TypeAdapter({_display(self._type)})"

    def _run(self, v, st):
        try:
            return self._v(v, st)
        except Invalid as e:
            errs = e.errs
        raise ValidationError(self._title, errs)

    def validate_python(self, object, /, *, strict=None, extra=None, from_attributes=None, context=None, by_alias=None, by_name=None):
        _core._refuse("validate_python", {"extra": extra, "by_alias": by_alias or None, "by_name": by_name})
        return self._run(object, _DataState(strict, "python", context, from_attributes))

    def validate_json(self, data, /, *, strict=None, extra=None, context=None, by_alias=None, by_name=None):
        _core._refuse("validate_json", {"extra": extra, "by_alias": by_alias or None, "by_name": by_name})
        try:
            v = _core.parse_json(data)
        except Invalid as e:
            errs = e.errs
        else:
            return self._run(v, _DataState(strict, "json", context))
        raise ValidationError(self._title, errs)

    def validate_strings(self, obj, /, **kw):
        _refuse("validate_strings")

    def get_default_value(self, **kw):
        _refuse("TypeAdapter.get_default_value")

    def rebuild(self, *, force=False, raise_errors=True, **kw):
        if force:
            _refuse("TypeAdapter.rebuild")

    def _dump(self, v, mode, *, include=None, exclude=None, by_alias=None, exclude_unset=False, exclude_defaults=False, exclude_none=False,
              exclude_computed_fields=False, round_trip=False, warnings=True, fallback=None, serialize_as_any=False, polymorphic_serialization=None, context=None, _text=False):
        if warnings == "error" or polymorphic_serialization is not None or exclude_computed_fields:
            _refuse("dump_python with warnings='error', polymorphic_serialization or exclude_computed_fields")
        if by_alias is None:
            by_alias = self._cfg.get("serialize_by_alias", False)
        st = SerState(mode, by_alias, exclude_unset, exclude_defaults, exclude_none, round_trip, context, fallback, serialize_as_any)
        st.text = _text
        return self._s(v, st, include, exclude), st

    def dump_python(self, instance, /, *, mode="python", **kw):
        return self._dump(instance, mode, **kw)[0]

    def dump_json(self, instance, /, *, indent=None, ensure_ascii=False, **kw):
        v, st = self._dump(instance, "json", _text=True, **kw)
        return _core.dumps(v, st, indent, ensure_ascii).encode()

    def json_schema(self, *, by_alias=True, ref_template="#/$defs/{model}", union_format="any_of", schema_generator=None, mode="validation"):
        from pydantic.json_schema import of_schema, GenerateJsonSchema
        if schema_generator not in (None, GenerateJsonSchema) or union_format != "any_of":
            _refuse("json_schema with schema_generator or union_format")
        return of_schema(self.core_schema, by_alias, ref_template, mode)


def create_model(model_name, /, *, __config__=None, __doc__=None, __base__=None, __module__=None, __validators__=None, __cls_kwargs__=None, **fields):
    bases = (BaseModel,) if __base__ is None else __base__ if isinstance(__base__, tuple) else (__base__,)
    ann, ns = {}, {}
    for n, d in fields.items():
        if isinstance(d, tuple):
            ann[n], ns[n] = d
            if ns[n] is ...:
                del ns[n]
        else:
            ann[n] = d
    ns.update(__validators__ or {})
    ns["__annotations__"] = ann
    ns["__module__"] = __module__ or _sys._getframemodulename(1) or "__main__"
    ns["__qualname__"] = model_name
    if __doc__:
        ns["__doc__"] = __doc__
    if __config__:
        ns["model_config"] = __config__
    return _types.new_class(model_name, bases, __cls_kwargs__ or {}, lambda d: d.update(ns))


def _bind(ps, args, kw, st, missing=None):
    """Validated arguments of a call: `(positional, by name)`. `ps`: parameters `(name, kind, validator or None, required)`, kinds as in `inspect`."""
    pos, named, errs = [], {}, []
    given, kw = kw, dict(kw)
    left = list(args)
    i = 0

    def check(v, x, *where):
        if v is None:
            return x
        try:
            return v(x, st)
        except Invalid as e:
            for w in reversed(where):
                _core.at(w, e.errs)
            errs.extend(e.errs)
    miss = lambda n, t, m: errs.append({"type": t, "loc": (n,), "msg": m, "input": _Args(args, given)})
    for n, kind, v, required in ps:
        if kind == 2:
            for x in left:
                pos.append(check(v, x, i))
                i += 1
            left = []
        elif kind == 4:
            for k in list(kw):
                named[k] = check(v, kw.pop(k), k)
        elif kind < 2 and left:
            pos.append(check(v, left.pop(0), i))
            if kind == 1 and n in kw:
                errs.append({"type": "multiple_argument_values", "loc": (n,), "msg": "Got multiple values for argument", "input": kw.pop(n)})
            i += 1
        elif kind and n in kw:
            named[n] = check(v, kw.pop(n), n)
        elif required and missing:
            miss(n, missing, "Field required")
        elif required:
            miss(n if kind else i, *(("missing_argument", "Missing required argument") if kind == 1 else ("missing_keyword_only_argument", "Missing required keyword only argument")
                                     if kind else ("missing_positional_only_argument", "Missing required positional only argument")))
            i += kind == 0
    for x in left:
        errs.append({"type": "unexpected_positional_argument", "loc": (i,), "msg": "Unexpected positional argument", "input": x})
        i += 1
    for k, x in kw.items():
        errs.append({"type": "unexpected_keyword_argument", "loc": (k,), "msg": "Unexpected keyword argument", "input": x})
    if errs:
        raise Invalid(errs)
    return pos, named


class _Args:
    def __init__(self, args, kw):
        self.args, self.kwargs = args, kw or None

    def __repr__(self):
        return f"ArgsKwargs({self.args!r}{f', {self.kwargs!r}' if self.kwargs else ''})"


def validate_call(func=None, /, *, config=None, validate_return=False):
    def dec(f):
        import inspect
        if isinstance(f, (classmethod, staticmethod, type)):
            raise PydanticUserError("`@validate_call` should be applied after `@classmethod` or `@staticmethod` (put `@validate_call` on top)" if not isinstance(f, type) else
                                    f"Unable to validate {f!r}: `validate_call` should be applied to functions, not classes (put `@validate_call` on top of `__init__` or `__new__` instead)",
                                    code="validate-call-type")
        cfg = _config(config)
        hints = _t.get_type_hints(f, include_extras=True)
        ps = []
        for n, p in inspect.signature(f).parameters.items():
            t = hints.get(n, _t.Any)
            fi = _field_from(t, p.default if isinstance(p.default, FieldInfo) else PydanticUndefined)
            if set(fi._given) - {"title", "description"}:
                _refuse("Field(…) with more than constraints in validate_call")
            if isinstance(t, _ALIAS) and t.__origin__ is _t.Unpack:
                _refuse("Unpack in validate_call")
            ps.append((n, int(p.kind), _core.compile(_gen(t, cfg, {}), cfg), p.default is p.empty))
        ret = _core.compile(_gen(hints["return"], cfg, {}), cfg) if validate_return and "return" in hints else None
        name = getattr(f, "__name__", repr(f))

        def run(g, *a):
            try:
                return g(*a, _DataState())
            except Invalid as e:
                errs = e.errs
            raise ValidationError(name, errs)

        @_ft.wraps(f)
        def w(*a, **k):
            a, k = run(_bind, ps, a, k)
            r = f(*a, **k)
            return r if ret is None else run(ret, r)
        w.raw_function = f
        return w
    return dec(func) if func is not None else dec


def with_config(config=None, /, **kw):
    if config is not None and kw:
        raise ValueError("Cannot specify both `config` and keyword arguments")

    def dec(c):
        c.__pydantic_config__ = config if config is not None else kw
        return c
    return dec


# ---------------------------------------------------------------- constrained types
def _kw(names, given):
    for k in given:
        if k not in names.split():
            raise TypeError(f"unexpected keyword argument {k!r}")
    return {k: v for k, v in given.items() if v is not None}


def conint(**kw): return _t.Annotated[int, Field(**_kw("strict gt ge lt le multiple_of", kw))]
def confloat(**kw): return _t.Annotated[float, Field(**_kw("strict gt ge lt le multiple_of allow_inf_nan", kw))]
def condecimal(**kw): return _t.Annotated[__import__("decimal").Decimal, Field(**_kw("strict gt ge lt le multiple_of max_digits decimal_places allow_inf_nan", kw))]
def condate(**kw): return _t.Annotated[__import__("datetime").date, Field(**_kw("strict gt ge lt le", kw))]
def constr(**kw): return _t.Annotated[str, StringConstraints(**kw)]
def conbytes(**kw): return _t.Annotated[bytes, Field(**_kw("min_length max_length strict", kw))]
def conlist(item_type, **kw): return _t.Annotated[list[item_type], _at.Len(_kw("min_length max_length", kw).get("min_length", 0), kw.get("max_length"))]
def conset(item_type, **kw): return _t.Annotated[set[item_type], Field(**_kw("min_length max_length", kw))]
def confrozenset(item_type, **kw): return _t.Annotated[frozenset[item_type], Field(**_kw("min_length max_length", kw))]


PositiveInt, NegativeInt = conint(gt=0), conint(lt=0)
NonNegativeInt, NonPositiveInt = conint(ge=0), conint(le=0)
PositiveFloat, NonNegativeFloat = confloat(gt=0), confloat(ge=0)
NegativeFloat, NonPositiveFloat = confloat(lt=0), confloat(le=0)
FiniteFloat = _t.Annotated[float, AllowInfNan(False)]
StrictInt, StrictStr, StrictBool = _t.Annotated[int, Strict()], _t.Annotated[str, Strict()], _t.Annotated[bool, Strict()]
StrictFloat, StrictBytes = _t.Annotated[float, Strict()], _t.Annotated[bytes, Strict()]


class Json:
    """`Json[T]`: a text or bytes in JSON, whose value is then validated as `T`."""

    def __class_getitem__(cls, t):
        return _t.Annotated[t, cls()]

    @classmethod
    def __get_pydantic_core_schema__(cls, source, handler):
        return {"type": "json", "schema": {"type": "any"}}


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
        return {"type": "union", "js": {"format": "password", "type": "string", "writeOnly": True},
                "choices": [{"type": "is-instance", "cls": cls}, core_schema.no_info_after_validator_function(cls, inner)],
                "serialization": core_schema.plain_serializer_function_ser_schema(str, when_used="json")}


class SecretStr(_Secret):
    pass


class SecretBytes(_Secret):
    pass


def _absent(name):
    """A type of pydantic that is not here: it can be imported, not used."""
    def no(*a, **k):
        _refuse(f"pydantic.{name}")
    return type(name, (), {"__new__": no, "__class_getitem__": classmethod(no), "__get_pydantic_core_schema__": classmethod(no), "__module__": "pydantic"})


for _n in ("""AnyUrl AnyHttpUrl FileUrl HttpUrl FtpUrl WebsocketUrl AnyWebsocketUrl UrlConstraints EmailStr NameEmail IPvAnyAddress IPvAnyInterface IPvAnyNetwork
              PostgresDsn CockroachDsn AmqpDsn RedisDsn MongoDsn KafkaDsn NatsDsn MySQLDsn MariaDBDsn ClickHouseDsn SnowflakeDsn UUID1 UUID3 UUID4 UUID5 UUID6
              UUID7 UUID8 FilePath DirectoryPath NewPath SocketPath Secret PaymentCardNumber ByteSize PastDate FutureDate PastDatetime FutureDatetime
              AwareDatetime NaiveDatetime EncodedBytes EncodedStr Base64Encoder Base64Bytes Base64Str Base64UrlBytes Base64UrlStr GetPydanticSchema JsonValue
              FailFast ImportString OnErrorOmit SerializeAsAny ValidateAs""").split():
    globals()[_n] = _absent(_n)


def __getattr__(name):
    if name in ("validator", "root_validator", "parse_obj_as", "schema_of", "schema_json_of", "BaseConfig", "Extra", "validate_email", "EncoderProtocol", "MISSING",
                "ModelWrapValidatorHandler", "PydanticForbiddenQualifier", "PydanticImportError", "PydanticErrorCodes"):
        _refuse(f"pydantic.{name}")
    raise AttributeError(f"module 'pydantic' has no attribute {name!r}")
