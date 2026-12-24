"""Constructors of core schemas: plain dicts describing how to validate and serialise a value."""
from typing import Any

CoreSchema = dict
CoreConfig = dict


def _mk(type_, **kw):
    d = {"type": type_}
    for k, v in kw.items():
        if v is not None:
            d[k] = v
    return d


def _simple(type_):
    def schema(**kw):
        return _mk(type_, **kw)
    schema.__name__ = type_ + "_schema"
    return schema


for _t in "any none bool int float str bytes decimal date time datetime timedelta callable uuid".split():
    globals()[_t + "_schema"] = _simple(_t)


def literal_schema(expected, **kw): return _mk("literal", expected=expected, **kw)
def enum_schema(cls, members=None, **kw): return _mk("enum", cls=cls, **kw)
def is_instance_schema(cls, **kw): return _mk("is-instance", cls=cls, **kw)
def is_subclass_schema(cls, **kw): return _mk("is-subclass", cls=cls, **kw)
def list_schema(items_schema=None, **kw): return _mk("list", items_schema=items_schema, **kw)
def set_schema(items_schema=None, **kw): return _mk("set", items_schema=items_schema, **kw)
def frozenset_schema(items_schema=None, **kw): return _mk("frozenset", items_schema=items_schema, **kw)
def tuple_schema(items_schema, variadic_item_index=None, **kw):
    return _mk("tuple", items_schema=items_schema, variadic_item_index=variadic_item_index, **kw)
def tuple_variable_schema(items_schema=None, **kw): return tuple_schema([items_schema or any_schema()], 0, **kw)
def tuple_positional_schema(items_schema, **kw): return tuple_schema(items_schema, **kw)
def dict_schema(keys_schema=None, values_schema=None, **kw): return _mk("dict", keys_schema=keys_schema, values_schema=values_schema, **kw)
def nullable_schema(schema, **kw): return _mk("nullable", schema=schema, **kw)
def union_schema(choices, **kw): return _mk("union", choices=choices, **kw)
def tagged_union_schema(choices, discriminator, **kw): return _mk("tagged-union", choices=choices, discriminator=discriminator, **kw)
def chain_schema(steps, **kw): return _mk("chain", steps=steps, **kw)
def lax_or_strict_schema(lax_schema, strict_schema, **kw): return _mk("lax-or-strict", lax_schema=lax_schema, strict_schema=strict_schema, **kw)
def json_or_python_schema(json_schema, python_schema, **kw): return _mk("json-or-python", json_schema=json_schema, python_schema=python_schema, **kw)
def with_default_schema(schema, default=None, default_factory=None, **kw):
    return {"type": "default", "schema": schema, "default": default, "default_factory": default_factory, **kw}
def custom_error_schema(schema, custom_error_type, custom_error_message=None, **kw):
    return _mk("custom-error", schema=schema, error_type=custom_error_type, message=custom_error_message, **kw)
def model_schema(cls, schema, **kw): return _mk("model", cls=cls, schema=schema, **kw)
def definitions_schema(schema, definitions): return schema


def _fn(kind, info):
    if kind == "plain":
        def schema(function, **kw):
            return _mk("function-plain", function=function, info=info, **kw)
    else:
        def schema(function, schema, **kw):
            return _mk("function-" + kind, function=function, schema=schema, info=info, **kw)
    return schema


for _k in ("before", "after", "wrap", "plain"):
    globals()[f"no_info_{_k}_validator_function"] = _fn(_k, False)
    globals()[f"with_info_{_k}_validator_function"] = _fn(_k, True)


def plain_serializer_function_ser_schema(function, *, is_field_serializer=None, info_arg=None, return_schema=None, when_used="always"):
    return {"type": "function-plain", "function": function, "info": info_arg, "when_used": when_used}


def wrap_serializer_function_ser_schema(function, *, is_field_serializer=None, info_arg=None, schema=None, return_schema=None, when_used="always"):
    return {"type": "function-wrap", "function": function, "info": info_arg, "when_used": when_used}


def to_string_ser_schema(*, when_used="json-unless-none"):
    return {"type": "function-plain", "function": str, "info": None, "when_used": when_used}


class ValidationInfo:
    def __init__(self, st, field_name=None, data=None, config=None):
        self.context, self.mode, self.field_name, self.data, self.config = st.context, st.mode, field_name, data, config

    def __repr__(self):
        return f"ValidationInfo(config={self.config!r}, context={self.context!r}, data={self.data!r}, field_name={self.field_name!r})"


FieldValidationInfo = ValidationInfo


class SerializationInfo:
    pass


FieldSerializationInfo = SerializationInfo
SerializerFunctionWrapHandler = ValidatorFunctionWrapHandler = Any


def __getattr__(name):
    if name.endswith("_schema") and not name.startswith("_"):
        raise NotImplementedError(f"core_schema.{name}")
    raise AttributeError(f"module 'pydantic_core.core_schema' has no attribute {name!r}")
