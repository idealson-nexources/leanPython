"""JSON schema of models."""
import pydantic as _p
from pydantic_core import PydanticUndefined, to_jsonable_python

JsonSchemaValue = dict


class GenerateJsonSchema:
    pass


def _title(n):
    return n.replace("_", " ").title()


def _of(s, defs, tpl):
    t = s["type"]
    go = lambda x: _of(x, defs, tpl)
    if t in ("int", "float", "str", "bytes", "bool", "decimal"):
        r = {"type": {"int": "integer", "float": "number", "str": "string", "bytes": "string", "bool": "boolean", "decimal": "number"}[t]}
        if t == "bytes":
            r["format"] = "binary"
        for a, b in (("gt", "exclusiveMinimum"), ("ge", "minimum"), ("lt", "exclusiveMaximum"), ("le", "maximum"), ("multiple_of", "multipleOf"),
                     ("min_length", "minLength"), ("max_length", "maxLength"), ("pattern", "pattern")):
            if a in s:
                r[b] = s[a]
        return r
    if t in ("list", "sequence", "set", "frozenset"):
        r = {"items": go(s["items_schema"]) if "items_schema" in s else {}, "type": "array"}
        if t in ("set", "frozenset"):
            r["uniqueItems"] = True
        for a, b in (("min_length", "minItems"), ("max_length", "maxItems")):
            if a in s:
                r[b] = s[a]
        return r
    if t == "tuple":
        if s.get("variadic_item_index") is not None:
            return {"items": go(s["items_schema"][0]), "type": "array"}
        n = len(s["items_schema"])
        return {"maxItems": n, "minItems": n, "prefixItems": [go(x) for x in s["items_schema"]], "type": "array"}
    if t == "dict":
        v = go(s["values_schema"]) if "values_schema" in s else True
        return {"additionalProperties": v or True, "type": "object"}
    if t == "none":
        return {"type": "null"}
    if t == "nullable":
        return {"anyOf": [go(s["schema"]), {"type": "null"}]}
    if t == "union":
        return {"anyOf": [go(c[0] if isinstance(c, tuple) else c) for c in s["choices"]]}
    if t == "tagged-union":
        return {"oneOf": [go(c) for c in s["choices"].values()]}
    if t == "literal":
        e = s["expected"]
        k = {str: "string", int: "integer", bool: "boolean"}.get(type(e[0]))
        r = {"const": e[0]} if len(e) == 1 else {"enum": list(e)}
        if k and all(type(x) is type(e[0]) for x in e):
            r["type"] = k
        return r
    if t == "enum":
        n = s["cls"].__name__
        vals = [m.value for m in s["cls"]]
        defs[n] = {"enum": vals, "title": n, "type": "string" if all(isinstance(v, str) for v in vals) else "integer"}
        return {"$ref": tpl.format(model=n)}
    if t == "model":
        n = s["cls"].__name__
        if n not in defs:
            defs[n] = {}
            defs[n] = _model(s["cls"], defs, tpl)
        return {"$ref": tpl.format(model=n)}
    if t in ("datetime", "date", "time"):
        return {"format": {"datetime": "date-time"}.get(t, t), "type": "string"}
    if t in ("function-before", "function-after", "function-wrap", "default", "custom-error"):
        return go(s["schema"])
    if t == "chain":
        return go(s["steps"][0])
    return {}


def _model(cls, defs, tpl, by_alias=True):
    _p._ready(cls)
    props, req = {}, []
    for s in cls.__pydantic_slots__:
        k = s.keys[0] if by_alias else s.name
        fi = s.info
        r = _of(_p._gen(fi.annotation, cls.model_config, {}), defs, tpl)
        if fi._constraints:
            r = {**r, **_of(_p._constrain(_p._gen(fi.annotation, cls.model_config, {}), fi._constraints), defs, tpl)}
        if fi.is_required():
            req.append(k)
        elif fi.default is not PydanticUndefined:
            r["default"] = to_jsonable_python(fi.default)
        if fi.description:
            r["description"] = fi.description
        if "$ref" not in r:
            r["title"] = fi.title or _title(k)
        props[k] = dict(sorted(r.items()))
    out = {"properties": props}
    if cls.__doc__:
        import inspect
        out["description"] = inspect.cleandoc(cls.__doc__)
    if req:
        out["required"] = req
    if cls.model_config.get("extra") == "forbid":
        out["additionalProperties"] = False
    out["title"] = cls.model_config.get("title") or cls.__name__
    out["type"] = "object"
    return dict(sorted(out.items()))


def model_json_schema(cls, by_alias=True, tpl="#/$defs/{model}"):
    defs = {}
    r = _model(cls, defs, tpl, by_alias)
    return {"$defs": dict(sorted(defs.items())), **r} if defs else r
