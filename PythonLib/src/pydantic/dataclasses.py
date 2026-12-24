"""Dataclasses with validation."""
import dataclasses as _dc
import typing as _t
import pydantic as _p
import pydantic_core as _core
from pydantic import Field, FieldInfo

_SAID = ("title", "description", "examples", "deprecated", "json_schema_extra")


def dataclass(_cls=None, /, *, init=False, repr=True, eq=True, order=False, unsafe_hash=False, frozen=False, config=None, validate_on_init=None,
              kw_only=False, slots=False):
    if init is not False:
        raise AssertionError("pydantic.dataclasses.dataclass only supports init=False")
    if slots:
        _p._refuse("a dataclass with slots")

    def wrap(c):
        if "__dataclass_fields__" in c.__dict__ or "__init__" in c.__dict__:
            _p._refuse("a class that is a dataclass already, or has its own __init__")
        if any(isinstance(v, (_p._Deco, _p._Computed)) for b in c.__mro__ for v in vars(b).values()):
            _p._refuse("validators, serializers and computed fields in a dataclass")
        cfg = _p._config(config if config is not None else getattr(c, "__pydantic_config__", None))
        for k in ("validate_assignment", "from_attributes", "frozen", "alias_generator", "validate_default", "revalidate_instances", "populate_by_name",
                  "validate_by_name", "ignored_types"):
            if cfg.get(k):
                _p._refuse(f"the configuration {k} in a dataclass")
        if cfg.get("extra") == "allow":
            _p._refuse("the configuration extra='allow' in a dataclass")
        infos = {}
        for b in reversed(c.__mro__[1:]):
            infos.update(b.__dict__.get("__pydantic_fields__", {}))
        for n in c.__dict__.get("__annotations__", {}):
            infos.pop(n, None)
            d = c.__dict__.get(n)
            if isinstance(d, FieldInfo):
                if set(d._given) - {"default", "default_factory", "repr", "kw_only", *_SAID}:
                    _p._refuse(f"{d!r} in a dataclass")
                infos[n] = d
                kw = {k: getattr(d, k) for k in ("default", "default_factory", "repr", "kw_only") if k in d._given}
                setattr(c, n, _dc.field(**kw))
        c = _dc.dataclass(c, init=False, repr=repr, eq=eq, order=order, unsafe_hash=unsafe_hash, frozen=frozen, kw_only=kw_only)
        if any(f._field_type is _dc._FIELD_INITVAR for f in c.__dataclass_fields__.values()):
            _p._refuse("dataclasses with an InitVar")
        try:
            hints = _t.get_type_hints(c, include_extras=True)
        except NameError as e:
            _p._refuse(f"a dataclass with an annotation whose names are not defined yet: {e}")
        c.__pydantic_config__ = cfg
        c.__pydantic_fields__ = {}
        c.__pydantic_members__ = members = []
        c.__pydantic_params__ = params = []
        for f in _dc.fields(c):
            fi = _p._field_from(hints[f.name], infos.get(f.name, _core.PydanticUndefined))
            if set(fi._given) - {"default", "default_factory", "repr", "kw_only", *_SAID}:
                _p._refuse(f"{fi!r} in a dataclass")
            if f.default is not _dc.MISSING and "default" not in fi._given:
                fi._set({**fi._given, "default": f.default})
            elif f.default_factory is not _dc.MISSING and "default_factory" not in fi._given:
                fi._set({**fi._given, "default_factory": f.default_factory})
            elif fi.default is not _core.PydanticUndefined and f.default is _dc.MISSING:
                _p._refuse("a default in Annotated, in a dataclass")
            c.__pydantic_fields__[f.name] = fi
            s = _p._gen(_t.Annotated[(fi.annotation, *fi.metadata)] if fi.metadata else fi.annotation, cfg, {})
            members.append((f.name, s, f.init and fi.is_required(), *(() if f.init else (False,))))
            if f.init:
                params.append((f.name, 3 if f.kw_only else 1, _core.compile(s, cfg), fi.is_required()))
        params.sort(key=lambda p: p[1])
        c.__init__ = __init__
        c.__pydantic_make__ = classmethod(_make)
        return c
    return wrap if _cls is None else wrap(_cls)


def _fill(self, values):
    set_ = object.__setattr__
    for f in _dc.fields(self):
        if f.name in values:
            set_(self, f.name, values[f.name])
        elif f.default is not _dc.MISSING:
            set_(self, f.name, f.default)
        elif f.default_factory is not _dc.MISSING:
            set_(self, f.name, f.default_factory())
    if hasattr(self, "__post_init__"):
        _core.user(self.__post_init__, (), values)


def _make(cls, values, st):
    r = cls.__new__(cls)
    _fill(r, values)
    return r


def __init__(self, /, *args, **kw):
    cls = type(self)
    ps = cls.__pydantic_params__
    if cls.__pydantic_config__.get("extra") != "forbid":
        kw = {k: v for k, v in kw.items() if any(k == p[0] for p in ps)}
    try:
        pos, named = _p._bind(ps, args, kw, _p._DataState(), "missing")
        _fill(self, {**dict(zip([p[0] for p in ps], pos)), **named})
        return
    except _core.Invalid as e:
        errs = e.errs
    raise _core.ValidationError(cls.__pydantic_config__.get("title") or cls.__name__, errs)


def is_pydantic_dataclass(c, /):
    return isinstance(c, type) and "__pydantic_fields__" in c.__dict__


def __getattr__(name):
    if name in ("rebuild_dataclass", "set_validation"):
        _p._refuse(f"pydantic.dataclasses.{name}")
    raise AttributeError(f"module 'pydantic.dataclasses' has no attribute {name!r}")
