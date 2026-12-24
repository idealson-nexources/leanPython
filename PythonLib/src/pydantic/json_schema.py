"""JSON schema of models and types, as pydantic makes it; what it cannot tell raises NotImplementedError."""
import dataclasses as _dc
import inspect as _inspect
import re as _re
import pydantic as _p
from pydantic_core import PydanticUndefined, PydanticSerializationError, to_jsonable_python

JsonSchemaValue = dict
JsonSchemaMode = str
_REF = "#/$defs/"
_LIMITS = (("gt", "exclusiveMinimum"), ("ge", "minimum"), ("lt", "exclusiveMaximum"), ("le", "maximum"), ("multiple_of", "multipleOf"))
_TYPES = {str: "string", int: "integer", float: "number", bool: "boolean", type(None): "null", list: "array"}
_FORMATS = {"datetime": "date-time", "date": "date", "time": "time", "timedelta": "duration", "uuid": "uuid"}


class GenerateJsonSchema:
    pass


def _name(s):
    """Has the type a name of its own, by which other schemas refer to it?"""
    if s["type"] in ("nullable", "default") or s["type"].startswith("function-") and "schema" in s:
        return _name(s["schema"])
    return s["type"] in ("model", "enum", "typed-dict", "dataclass", "later")


def _value(v):
    """A default as JSON data."""
    try:
        return to_jsonable_python(v)
    except PydanticSerializationError:
        return PydanticUndefined


def _about(r, a):
    """`r` with what `Field(...)` says of the field."""
    r = dict(r)
    for k in ("title", "description"):
        if a.get(k) is not None:
            r[k] = a[k]
    if a.get("examples") is not None:
        r["examples"] = to_jsonable_python(a["examples"])
    if a.get("deprecated"):
        r["deprecated"] = True
    extra = a.get("json_schema_extra")
    if callable(extra):
        _p._refuse("a function as json_schema_extra")
    r.update(to_jsonable_python(extra or {}))
    return r


class _Maker:
    def __init__(self, by_alias, mode):
        if mode not in ("validation", "serialization"):
            raise ValueError(f"mode {mode!r}")
        self.by_alias, self.out, self.defs, self.of = by_alias, mode == "serialization", {}, {}

    def limits(self, s, names):
        return {b: s[a] for a, b in names if a in s}

    def lengths(self, s, what):
        return self.limits(s, (("min_length", "min" + what), ("max_length", "max" + what)))

    def go(self, s):
        if "js" in s:
            return dict(s["js"])
        if self.out and "serialization" in s:
            _p._refuse("the JSON schema of what a serializer gives")
        r = self.kind(s, s["type"])
        return _about(r, s["about"]) if "about" in s else r

    def named(self, cls, make):
        """A reference to the class, whose schema goes to `$defs`."""
        n = _re.sub(r"[^a-zA-Z0-9.\-_]", "_", cls.__name__)
        if self.of.setdefault(n, cls) is not cls:
            _p._refuse(f"the JSON schema of two types with the name {cls.__name__}")
        if n not in self.defs:
            self.defs[n] = None
            self.defs[n] = make()
        return {"$ref": _REF + n}

    def union(self, parts):
        out = []
        for p in parts:
            for x in p["anyOf"] if list(p) == ["anyOf"] else [p]:
                if x not in out:
                    out.append(x)
        return out[0] if len(out) == 1 else {"anyOf": out}

    def kind(self, s, t):
        go = self.go
        if t == "any":
            return {}
        if t in ("int", "float"):
            return {"type": "integer" if t == "int" else "number", **self.limits(s, _LIMITS)}
        if t == "bool":
            return {"type": "boolean"}
        if t == "str":
            if hasattr(s.get("pattern"), "pattern"):
                _p._refuse("the JSON schema of a compiled pattern")
            return {"type": "string", **self.lengths(s, "Length"), **({"pattern": s["pattern"]} if "pattern" in s else {})}
        if t == "bytes":
            return {"type": "string", "format": "binary", **self.lengths(s, "Length")}
        if t == "decimal":
            if any(k in s for k in ("gt", "ge", "lt", "le", "multiple_of", "max_digits", "decimal_places")):
                _p._refuse("the JSON schema of a Decimal with constraints")
            return {"type": "string"} if self.out else {"anyOf": [{"type": "number"}, {"type": "string"}]}
        if t in _FORMATS:
            return {"format": _FORMATS[t], "type": "string"}
        if t == "own" and s["format"] == "path":
            return {"format": "path", "type": "string"}
        if t == "own":
            return {"format": s["format"], "type": "string"}
        if t in ("list", "sequence", "set", "frozenset", "deque"):
            r = {"items": go(s["items_schema"]) if "items_schema" in s else {}, "type": "array", **self.lengths(s, "Items")}
            return {**r, "uniqueItems": True} if t in ("set", "frozenset") else r
        if t == "tuple":
            v = s.get("variadic_item_index")
            if v is not None:
                if len(s["items_schema"]) != 1:
                    _p._refuse("the JSON schema of a tuple with items before or after a part of any length")
                return {"items": go(s["items_schema"][0]), "type": "array", **self.lengths(s, "Items")}
            n = len(s["items_schema"])
            return {"maxItems": n, "minItems": n, **({"prefixItems": [go(x) for x in s["items_schema"]]} if n else {}), "type": "array"}
        if t in ("dict", "ordered-dict"):
            r = {"type": "object", **self.lengths(s, "Properties")}
            k = go(s["keys_schema"]) if "keys_schema" in s else {}
            k.pop("title", None)
            pat = k.pop("pattern", None)
            v = go(s["values_schema"]) if "values_schema" in s else {}
            if pat is None:
                r["additionalProperties"] = v or True
            else:
                r["patternProperties"] = {pat: v}
            if k.get("type") == "string" and len(k) > 1 or "$ref" in k:
                k.pop("type", None)
                r["propertyNames"] = k
            return r
        if t == "none":
            return {"type": "null"}
        if t == "nullable":
            return self.union([go(s["schema"]), {"type": "null"}])
        if t == "union":
            return self.union([go(c[0] if isinstance(c, tuple) else c) for c in s["choices"]])
        if t == "tagged-union":
            d = s["discriminator"]
            one, names = [], {}
            for k, c in s["choices"].items():
                r = go(c)
                if r not in one:
                    one.append(r)
                if "$ref" in r:
                    names[str(getattr(k, "value", k))] = r["$ref"]
            r = {"oneOf": one}
            if isinstance(d, str):
                keys = [self.key(next(x for x in c["cls"].__pydantic_slots__ if x.name == d)) for c in s["choices"].values()]
                if len(set(keys)) == 1:
                    r["discriminator"] = {"mapping": names, "propertyName": keys[0]}
            return r
        if t == "literal":
            e = [getattr(x, "value", x) for x in s["expected"]]
            e = [x.decode() if isinstance(x, bytes) else x for x in e]
            r = {"const": e[0]} if len(e) == 1 else {"enum": e}
            k = {type(x) for x in e}
            return {**r, "type": _TYPES[k.pop()]} if len(k) == 1 else r
        if t == "enum":
            return self.named(s["cls"], lambda: self.enum(s["cls"]))
        if t == "model":
            return self.named(s["cls"], lambda: self.model(s["cls"]))
        if t in ("typed-dict", "dataclass"):
            return self.named(s["cls"], lambda: self.members(s))
        if t == "later":
            return self.kind(s["of"], s["of"]["type"])
        if t == "named-tuple":
            ds = s["cls"]._field_defaults
            items = []
            for n, x in s["members"]:
                r = go(x)
                if n in ds and (v := _value(ds[n])) is not PydanticUndefined:
                    r["default"] = v
                items.append(self.titled(r, x, n))
            return {"maxItems": len(items), "minItems": len(items) - len(ds), "prefixItems": items, "type": "array"}
        if t == "json":
            return go(s["schema"]) if self.out else {"contentMediaType": "application/json", "contentSchema": go(s["schema"]), "type": "string"}
        if t == "function-plain":
            if self.out:
                _p._refuse("the JSON schema of what a PlainValidator gives")
            return {}
        if t == "function-after" and getattr(s["function"], "constraint", False):
            _p._refuse("the JSON schema of a constraint on another type than its own")
        if t.startswith("function-") or t in ("default", "custom-error"):
            return go(s["schema"])
        if t == "chain":
            return go(s["steps"][-1 if self.out else 0])
        if t == "is-subclass":
            return {}
        if t in ("is-instance", "callable", "type"):
            what = {"callable": "CallableSchema"}.get(t, f"IsInstanceSchema ({s.get('cls', type)})")
            raise _p.PydanticInvalidForJsonSchema(f"Cannot generate a JsonSchema for core_schema.{what}", code="invalid-for-json-schema")
        _p._refuse(f"the JSON schema of {t}")

    def titled(self, r, s, name):
        if "title" not in r and not _name(s):
            r["title"] = name.title().replace("_", " ").strip()
        return r

    def enum(self, cls):
        e = [to_jsonable_python(m.value) for m in cls]
        r = {"enum": e, "title": cls.__name__}
        if cls.__doc__ and cls.__doc__ != "An enumeration.":
            r["description"] = _inspect.cleandoc(cls.__doc__)
        k = {type(x) for x in e}
        return {**r, "type": _TYPES[k.pop()]} if len(k) == 1 and next(iter(k)) in _TYPES else r

    def key(self, slot):
        if not self.by_alias:
            return slot.name
        if self.out:
            return slot.out
        if not isinstance(slot.keys[0], str):
            _p._refuse("the JSON schema of a field with an AliasPath")
        return slot.keys[0]

    def field(self, s, fi, name):
        r = self.go(s)
        if fi.default is not PydanticUndefined and (v := _value(fi.default)) is not PydanticUndefined:
            r = {**r, "default": v}
        return self.titled(_about(r, fi.__dict__), s, name)

    def model(self, cls):
        _p._ready(cls)
        cfg = cls.model_config
        root = issubclass(cls, _p.RootModel)
        if self.out and cls.__pydantic_ms__ is not None:
            _p._refuse("the JSON schema of what a serializer gives")
        props, req = {}, []
        for s in cls.__pydantic_slots__:
            fi = s.info
            if root:
                out = _about(self.go(s.schema), fi.__dict__)
                if fi.default is not PydanticUndefined:
                    out["default"] = _value(fi.default)
                break
            if self.out and fi.exclude:
                continue
            k = self.key(s)
            if fi.is_required():
                req.append(k)
            props[k] = self.field(s.schema, fi, k)
        else:
            out = {"properties": props, "type": "object"}
        if self.out and not root:
            for n, c in cls.model_computed_fields.items():
                k = c.alias if self.by_alias and c.alias else n
                t = c.return_type
                x = _p._gen(t, cfg, {"g": vars(__import__("sys").modules[cls.__module__])}) if t is not PydanticUndefined else {"type": "any"}
                r = _about(self.go(x), {"title": c.title, "description": c.description or c.prop.__doc__ and _inspect.cleandoc(c.prop.__doc__)})
                props[k] = self.titled({**r, "readOnly": True}, x, k)
                req.append(k)
        if cls.__doc__:
            out.setdefault("description", _inspect.cleandoc(cls.__doc__))
        if req:
            out["required"] = req
        if cfg.get("extra") in ("forbid", "allow") and not root:
            out["additionalProperties"] = cfg["extra"] == "allow"
        out["title"] = cfg.get("title") or cls.__name__
        extra = cfg.get("json_schema_extra")
        if callable(extra):
            extra(out) if len(_inspect.signature(extra).parameters) == 1 else extra(out, cls)
        else:
            out.update(to_jsonable_python(extra or {}))
        return out

    def members(self, s):
        """A TypedDict or a dataclass."""
        cls, cfg = s["cls"], s["cfg"]
        dc = s["type"] == "dataclass"
        fs = cls.__dataclass_fields__ if dc else {}
        infos = getattr(cls, "__pydantic_fields__", {}) if dc else {}
        props, req = {}, []
        for n, x, required, *_ in s["members"]:
            fi = infos.get(n)
            if fi is None:
                fi = _p.FieldInfo(**({} if n not in fs or fs[n].default is _dc.MISSING else {"default": fs[n].default}))
            props[n] = self.field(x, fi, n)
            if required:
                req.append(n)
        out = {"properties": props, "type": "object", "title": cfg.get("title") or cls.__name__}
        if cls.__doc__ and not (dc and cls.__doc__.startswith(cls.__name__ + "(")):
            out["description"] = _inspect.cleandoc(cls.__doc__)
        if req:
            out["required"] = req
        if cfg.get("extra") == "forbid":
            out["additionalProperties"] = False
        out.update(to_jsonable_python(cfg.get("json_schema_extra") or {}))
        return out

    def whole(self, s, tpl):
        r = self.go(s)
        top = r.get("$ref")
        used = set()

        def refs(x):
            if isinstance(x, dict):
                if isinstance(x.get("$ref"), str) and x["$ref"].startswith(_REF):
                    n = x["$ref"][len(_REF):]
                    if n not in used:
                        used.add(n)
                        refs(self.defs[n])
                for k, v in x.items():
                    if k not in ("default", "examples"):
                        refs(v)
            elif isinstance(x, list):
                for v in x:
                    refs(v)
        if top and len(r) == 1:
            n = top[len(_REF):]
            refs(self.defs[n])
            if n not in used:
                r = self.defs[n]
            else:
                refs(r)
        else:
            refs(r)

        def final(x, parent=None):
            if isinstance(x, dict):
                ks = x if parent in ("properties", "default") else sorted(x)
                if parent == "default":
                    return x
                return {k: tpl.format(model=x[k][len(_REF):]) if k == "$ref" or parent == "mapping" else final(x[k], k) for k in ks}
            return [final(v, parent) for v in x] if isinstance(x, list) else x
        r = final(r)
        defs = {n: final(self.defs[n]) for n in sorted(self.defs) if n in used}
        return {"$defs": defs, **r} if defs else r


def model_json_schema(cls, by_alias=True, ref_template=_REF + "{model}", mode="validation"):
    return _Maker(by_alias, mode).whole({"type": "model", "cls": cls}, ref_template)


def of_schema(s, by_alias=True, ref_template=_REF + "{model}", mode="validation"):
    return _Maker(by_alias, mode).whole(s, ref_template)


def __getattr__(name):
    if name in ("models_json_schema", "SkipJsonSchema", "Examples", "WithJsonSchema"):
        if name == "WithJsonSchema":
            return _p.WithJsonSchema
        _p._refuse(f"pydantic.json_schema.{name}")
    raise AttributeError(f"module 'pydantic.json_schema' has no attribute {name!r}")
