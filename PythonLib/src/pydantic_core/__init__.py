"""Validation and serialisation engine working on core schemas."""
import enum as _enum
import json as _json
import types as _types
from collections.abc import Mapping as _Mapping, Sequence as _Sequence
from pydantic_core import core_schema
from pydantic_core.core_schema import CoreSchema, CoreConfig, ValidationInfo

__version__ = "2.27.0"


class PydanticUndefinedType:
    def __repr__(self):
        return "PydanticUndefined"

    def __copy__(self):
        return self

    def __deepcopy__(self, memo):
        return self


PydanticUndefined = PydanticUndefinedType()
MISSING = PydanticUndefined


class PydanticOmit(Exception):
    pass


class PydanticUseDefault(Exception):
    pass


class PydanticSerializationError(ValueError):
    pass


class PydanticCustomError(ValueError):
    def __init__(self, error_type, message_template, context=None):
        super().__init__(message_template)
        self.type, self.message_template, self.context = error_type, message_template, context

    def message(self):
        return self.message_template.format(**(self.context or {}))
    __str__ = message


class PydanticKnownError(ValueError):
    def __init__(self, error_type, context=None):
        self.type, self.context = error_type, context


def _short(v):
    s = repr(v)
    return s if len(s) <= 50 else s[:25] + "..." + s[-24:]


class ValidationError(ValueError):
    def __init__(self, title, errs):
        self.title = title
        self._errs = errs

    @classmethod
    def from_exception_data(cls, title, line_errors, input_type="python", hide_input=False):
        out = []
        for e in line_errors:
            t = e["type"]
            typ, msg = (t.type, t.message()) if isinstance(t, PydanticCustomError) else (t, e.get("msg", t))
            out.append({"type": typ, "loc": tuple(e.get("loc", ())), "msg": msg, "input": e.get("input")})
        return cls(title, out)

    def error_count(self):
        return len(self._errs)

    def errors(self, *, include_url=True, include_context=True, include_input=True):
        out = []
        for e in self._errs:
            e = dict(e)
            if not include_context:
                e.pop("ctx", None)
            if not include_input:
                e.pop("input", None)
            if include_url:
                e["url"] = _url(e["type"])
            out.append(e)
        return out

    def json(self, *, indent=None, **kw):
        return _json.dumps(self.errors(**kw), indent=indent, default=str)

    def __str__(self):
        n = len(self._errs)
        lines = [f"{n} validation error{'' if n == 1 else 's'} for {self.title}"]
        for e in self._errs:
            if e["loc"]:
                lines.append(".".join(map(str, e["loc"])))
            lines.append(f"  {e['msg']} [type={e['type']}, input_value={_short(e['input'])}, input_type={type(e['input']).__name__}]")
            lines.append(f"    For further information visit {_url(e['type'])}")
        return "\n".join(lines)
    __repr__ = __str__


ValidationError.__module__ = "pydantic_core._pydantic_core"


def _url(t):
    return f"https://errors.pydantic.dev/2.10/v/{t}"


class Invalid(Exception):
    """Line errors on their way up to the entry point."""

    def __init__(self, errs):
        self.errs = errs


def bad(type_, msg, value, **ctx):
    e = {"type": type_, "loc": (), "msg": msg, "input": value}
    if ctx:
        e["ctx"] = ctx
    return Invalid([e])


def at(loc, errs):
    for e in errs:
        e["loc"] = (loc,) + e["loc"]
    return errs


class State:
    __slots__ = ("strict", "mode", "context", "attrs")

    def __init__(self, strict=None, mode="python", context=None, attrs=None):
        self.strict, self.mode, self.context, self.attrs = strict, mode, context, attrs


def user(f, args, value):
    """Call user code, turning its ValueError and AssertionError into validation errors."""
    try:
        return f(*args)
    except ValidationError as e:
        raise Invalid([dict(x) for x in e._errs]) from None
    except PydanticCustomError as e:
        raise bad(e.type, e.message(), value, **(e.context or {})) from None
    except PydanticKnownError as e:
        raise bad(e.type, e.type, value) from None
    except ValueError as e:
        raise bad("value_error", f"Value error, {e}", value, error=e) from None
    except AssertionError as e:
        raise bad("assertion_error", f"Assertion failed, {e}" if e.args else "Assertion failed, ", value, error=e) from None


# ---------------------------------------------------------------- validators
def _plural(n, w):
    return f"{n} {w}" + ("" if n == 1 else "s")


def _num_checks(s):
    out = []
    for k, op, typ, text in (("gt", lambda v, b: v > b, "greater_than", "greater than"), ("ge", lambda v, b: v >= b, "greater_than_equal", "greater than or equal to"),
                             ("lt", lambda v, b: v < b, "less_than", "less than"), ("le", lambda v, b: v <= b, "less_than_equal", "less than or equal to"),
                             ("multiple_of", lambda v, b: v % b == 0, "multiple_of", "a multiple of")):
        if k in s:
            out.append((op, s[k], typ, f"Input should be {text} {s[k]}", k))
    return out


def _check(v, checks, raw):
    for op, b, typ, msg, k in checks:
        if not op(v, b):
            raise bad(typ, msg, raw, **{k: b})
    return v


def _v_int(s, cfg):
    strict = s.get("strict", cfg.get("strict"))
    checks = _num_checks(s)

    def f(v, st):
        if isinstance(v, int) and not isinstance(v, bool):
            r = v if type(v) is int else int(v)
        elif st.strict if st.strict is not None else strict:
            raise bad("int_type", "Input should be a valid integer", v)
        elif isinstance(v, bool):
            r = int(v)
        elif isinstance(v, float) or hasattr(v, "as_tuple"):
            if v != v or v in (float("inf"), float("-inf")):
                raise bad("finite_number", "Input should be a finite number", v)
            if v != int(v):
                raise bad("int_from_float", "Input should be a valid integer, got a number with a fractional part", v)
            r = int(v)
        elif isinstance(v, (str, bytes)):
            try:
                t = (v if isinstance(v, str) else v.decode()).strip()
                a, dot, b = t.partition(".")
                r = int(a if dot and a and not b.strip("0") else t)
            except ValueError:
                raise bad("int_parsing", "Input should be a valid integer, unable to parse string as an integer", v) from None
        else:
            raise bad("int_type", "Input should be a valid integer", v)
        return _check(r, checks, v) if checks else r
    return f


def _v_float(s, cfg):
    strict = s.get("strict", cfg.get("strict"))
    checks = _num_checks(s)
    inf = s.get("allow_inf_nan", cfg.get("allow_inf_nan", True))

    def f(v, st):
        if isinstance(v, float):
            r = v
        elif isinstance(v, int) and not isinstance(v, bool):
            r = float(v)
        elif st.strict if st.strict is not None else strict:
            raise bad("float_type", "Input should be a valid number", v)
        elif isinstance(v, (str, bytes)):
            try:
                r = float(v)
            except ValueError:
                raise bad("float_parsing", "Input should be a valid number, unable to parse string as a number", v) from None
        elif hasattr(v, "__float__") or isinstance(v, bool):
            r = float(v)
        else:
            raise bad("float_type", "Input should be a valid number", v)
        if not inf and (r != r or r in (float("inf"), float("-inf"))):
            raise bad("finite_number", "Input should be a finite number", v)
        return _check(r, checks, v)
    return f


_TRUE = {1, "1", "true", "t", "yes", "y", "on"}
_FALSE = {0, "0", "false", "f", "no", "n", "off"}


def _v_bool(s, cfg):
    strict = s.get("strict", cfg.get("strict"))

    def f(v, st):
        if isinstance(v, bool):
            return v
        if not (st.strict if st.strict is not None else strict):
            if isinstance(v, bytes):
                v = v.decode()
            if isinstance(v, (int, float, str)):
                k = v.lower() if isinstance(v, str) else v
                if k in _TRUE:
                    return True
                if k in _FALSE:
                    return False
                raise bad("bool_parsing", "Input should be a valid boolean, unable to interpret input", v)
        raise bad("bool_type", "Input should be a valid boolean", v)
    return f


def _v_str(s, cfg):
    strict = s.get("strict", cfg.get("strict"))
    lo, hi, pat = s.get("min_length", cfg.get("str_min_length")), s.get("max_length", cfg.get("str_max_length")), s.get("pattern")
    strip = s.get("strip_whitespace", cfg.get("str_strip_whitespace"))
    lower, upper = s.get("to_lower", cfg.get("str_to_lower")), s.get("to_upper", cfg.get("str_to_upper"))
    if pat is not None:
        import re
        rx = re.compile(pat)

    def f(v, st):
        if isinstance(v, str):
            r = v if type(v) is str else str.__str__(v) if not isinstance(v, _enum.Enum) else v.value
        elif isinstance(v, (bytes, bytearray)) and not (st.strict if st.strict is not None else strict):
            try:
                r = bytes(v).decode()
            except UnicodeDecodeError:
                raise bad("string_unicode", "Input should be a valid string, unable to parse raw data as a unicode string", v) from None
        elif isinstance(v, (int, float)) and not isinstance(v, bool) and cfg.get("coerce_numbers_to_str"):
            r = str(v)
        else:
            raise bad("string_type", "Input should be a valid string", v)
        if strip:
            r = r.strip()
        if lo is not None and len(r) < lo:
            raise bad("string_too_short", f"String should have at least {_plural(lo, 'character')}", v, min_length=lo)
        if hi is not None and len(r) > hi:
            raise bad("string_too_long", f"String should have at most {_plural(hi, 'character')}", v, max_length=hi)
        if pat is not None and rx.search(r) is None:
            p = pat if isinstance(pat, str) else pat.pattern
            raise bad("string_pattern_mismatch", f"String should match pattern '{p}'", v, pattern=p)
        return r.lower() if lower else r.upper() if upper else r
    return f


def _v_bytes(s, cfg):
    strict = s.get("strict", cfg.get("strict"))
    lo, hi = s.get("min_length"), s.get("max_length")

    def f(v, st):
        if isinstance(v, bytes):
            r = v
        elif isinstance(v, (str, bytearray)) and (st.mode == "json" or not (st.strict if st.strict is not None else strict)):
            r = v.encode() if isinstance(v, str) else bytes(v)
        else:
            raise bad("bytes_type", "Input should be a valid bytes", v)
        if lo is not None and len(r) < lo:
            raise bad("bytes_too_short", f"Data should have at least {_plural(lo, 'byte')}", v, min_length=lo)
        if hi is not None and len(r) > hi:
            raise bad("bytes_too_long", f"Data should have at most {_plural(hi, 'byte')}", v, max_length=hi)
        return r
    return f


def _or(items):
    items = [repr(x) for x in items]
    return items[0] if len(items) == 1 else ", ".join(items[:-1]) + " or " + items[-1]


def _v_literal(s, cfg):
    exp = s["expected"]

    def f(v, st):
        for x in exp:
            if type(x) is type(v) and x == v:
                return x
        for x in exp:
            if not isinstance(v, (bool, float)) and x == v:
                return x
        raise bad("literal_error", f"Input should be {_or(exp)}", v, expected=_or(exp))
    return f


def _v_enum(s, cfg):
    cls = s["cls"]
    strict = s.get("strict", cfg.get("strict"))
    use = cfg.get("use_enum_values")

    def f(v, st):
        if isinstance(v, cls):
            r = v
        elif st.mode != "json" and (st.strict if st.strict is not None else strict):
            raise bad("is_instance_of", f"Input should be an instance of {cls.__name__}", v)
        else:
            try:
                r = cls(v)
            except (ValueError, TypeError):
                raise bad("enum", f"Input should be {_or([m.value for m in cls])}", v) from None
        return r.value if use else r
    return f


def _items(vals, fv, st):
    if fv is None:
        return list(vals)
    out = []
    errs = []
    i = 0
    for x in vals:
        try:
            out.append(fv(x, st))
        except Invalid as e:
            errs += at(i, e.errs)
        i += 1
    if errs:
        raise Invalid(errs)
    return out


def _len_check(s, what, raw, n):
    lo, hi = s.get("min_length"), s.get("max_length")
    if lo is not None and n < lo:
        raise bad("too_short", f"{what} should have at least {_plural(lo, 'item')} after validation, not {n}", raw, field_type=what, min_length=lo, actual_length=n)
    if hi is not None and n > hi:
        raise bad("too_long", f"{what} should have at most {_plural(hi, 'item')} after validation, not {n}", raw, field_type=what, max_length=hi, actual_length=n)


def _seq(name, conv, own, lax):
    def build(s, cfg):
        strict = s.get("strict", cfg.get("strict"))
        fv = compile(s["items_schema"], cfg) if "items_schema" in s else None

        def f(v, st):
            if not isinstance(v, own) and not (st.mode == "json" and isinstance(v, list)):
                if (st.strict if st.strict is not None else strict) or not (isinstance(v, lax) or type(v).__name__ in (
                        "dict_keys", "dict_values", "generator", "deque")) or isinstance(v, (str, bytes, dict)):
                    raise bad(f"{name}_type" if name != "frozenset" else "frozen_set_type", f"Input should be a valid {name}", v)
            r = conv(_items(v, fv, st))
            _len_check(s, name.capitalize(), v, len(r))
            return r
        return f
    return build


def _v_tuple(s, cfg):
    strict = s.get("strict", cfg.get("strict"))
    its = [compile(x, cfg) for x in s["items_schema"]]
    var = s.get("variadic_item_index")

    def f(v, st):
        if not isinstance(v, tuple) and not (st.mode == "json" and isinstance(v, list)):
            if (st.strict if st.strict is not None else strict) or isinstance(v, (str, bytes, dict)) or not (
                    isinstance(v, (list, set, frozenset)) or type(v).__name__ in ("dict_keys", "dict_values", "generator", "deque")):
                raise bad("tuple_type", "Input should be a valid tuple", v)
        vals = list(v)
        if var is not None and len(its) == 1:
            r = _items(vals, its[0], st)
        else:
            if var is not None:
                k = max(0, len(vals) - len(its) + 1)
                fs = its[:var] + [its[var]] * k + its[var + 1:]
            else:
                fs = its
            errs = []
            r = []
            for i, g in enumerate(fs):
                if i >= len(vals):
                    errs.append({"type": "missing", "loc": (i,), "msg": "Field required", "input": v})
                    continue
                try:
                    r.append(g(vals[i], st))
                except Invalid as e:
                    errs += at(i, e.errs)
            if len(vals) > len(fs):
                raise bad("too_long", f"Tuple should have at most {_plural(len(fs), 'item')} after validation, not {len(vals)}", v,
                          field_type="Tuple", max_length=len(fs), actual_length=len(vals))
            if errs:
                raise Invalid(errs)
        _len_check(s, "Tuple", v, len(r))
        return tuple(r)
    return f


def _v_dict(s, cfg):
    strict = s.get("strict", cfg.get("strict"))
    fk = compile(s["keys_schema"], cfg) if "keys_schema" in s else None
    fv = compile(s["values_schema"], cfg) if "values_schema" in s else None

    def f(v, st):
        if not isinstance(v, dict) and ((st.strict if st.strict is not None else strict) or not isinstance(v, _Mapping)):
            raise bad("dict_type", "Input should be a valid dictionary", v)
        out = {}
        errs = []
        for k, x in v.items():
            k2, x2 = k, x
            if fk is not None:
                try:
                    k2 = fk(k, st)
                except Invalid as e:
                    errs += at(k, at("[key]", e.errs))
            if fv is not None:
                try:
                    x2 = fv(x, st)
                except Invalid as e:
                    errs += at(k, e.errs)
            out[k2] = x2
        if errs:
            raise Invalid(errs)
        _len_check(s, "Dictionary", v, len(out))
        return out
    return f


def _v_nullable(s, cfg):
    g = compile(s["schema"], cfg)
    return lambda v, st: None if v is None else g(v, st)


def label(s):
    """Name of a union branch in error locations."""
    t = s["type"]
    if t in ("model", "enum", "is-instance", "dataclass"):
        n = s["cls"].__name__
        return n if t != "is-instance" else f"is-instance[{n}]"
    if t in ("list", "set", "frozenset"):
        return f"{t}[{label(s['items_schema']) if 'items_schema' in s else 'any'}]"
    if t == "dict":
        return f"dict[{label(s['keys_schema']) if 'keys_schema' in s else 'any'},{label(s['values_schema']) if 'values_schema' in s else 'any'}]"
    if t == "tuple":
        return f"tuple[{', '.join(map(label, s['items_schema']))}{', ...' if s.get('variadic_item_index') is not None else ''}]"
    if t == "literal":
        return f"literal[{','.join(map(repr, s['expected']))}]"
    if t == "nullable":
        return f"nullable[{label(s['schema'])}]"
    if t == "chain":
        return f"chain[{','.join(map(label, s['steps']))}]"
    if t.startswith("function-"):
        n = getattr(s["function"], "__name__", repr(s["function"]))
        return f"{t}[{n}()]" if "schema" not in s else f"{t}[{n}(), {label(s['schema'])}]"
    if t in ("default", "custom-error"):
        return label(s["schema"])
    return t


def _v_union(s, cfg):
    cs = [c[0] if isinstance(c, tuple) else c for c in s["choices"]]
    fs = [compile(c, cfg) for c in cs]
    labels = [c[1] if isinstance(c, tuple) else label(c) for c in s["choices"]]
    ltr = s.get("mode") == "left_to_right"

    def f(v, st):
        if not ltr:
            old = st.strict
            if old is not True:
                st.strict = True
                try:
                    for g in fs:
                        try:
                            return g(v, st)
                        except Invalid:
                            pass
                finally:
                    st.strict = old
        errs = []
        for g, l in zip(fs, labels):
            try:
                return g(v, st)
            except Invalid as e:
                errs += at(l, e.errs)
        raise Invalid(errs)
    return f


def _v_tagged(s, cfg):
    fs = {k: compile(c, cfg) for k, c in s["choices"].items()}
    d = s["discriminator"]

    def f(v, st):
        if callable(d):
            tag = d(v)
        elif isinstance(v, dict):
            tag = v.get(d, PydanticUndefined)
        else:
            tag = getattr(v, d, PydanticUndefined)
        if tag is PydanticUndefined or tag is None:
            raise bad("union_tag_not_found", f"Unable to extract tag using discriminator {d!r}", v)
        tag = getattr(tag, "value", tag) if tag not in fs else tag
        if tag not in fs:
            exp = ", ".join(repr(k) for k in fs)
            raise bad("union_tag_invalid", f"Input tag '{tag}' found using {d!r} does not match any of the expected tags: {exp}", v)
        try:
            return fs[tag](v, st)
        except Invalid as e:
            raise Invalid(at(tag, e.errs)) from None
    return f


def _v_instance(s, cfg):
    cls = s["cls"]
    name = s.get("cls_repr") or getattr(cls, "__name__", repr(cls))

    def f(v, st):
        if isinstance(v, cls):
            return v
        raise bad("is_instance_of", f"Input should be an instance of {name}", v, **{"class": name})
    return f


def _v_subclass(s, cfg):
    cls = s["cls"]

    def f(v, st):
        if isinstance(v, type) and issubclass(v, cls):
            return v
        raise bad("is_subclass_of", f"Input should be a subclass of {cls.__name__}", v)
    return f


def _v_chain(s, cfg):
    fs = [compile(x, cfg) for x in s["steps"]]

    def f(v, st):
        for g in fs:
            v = g(v, st)
        return v
    return f


def _v_function(s, cfg):
    kind = s["type"][9:]
    fn = s["function"]
    info = s["info"]
    g = compile(s["schema"], cfg) if kind != "plain" else None
    name = s.get("field_name")

    def extra(st):
        return (ValidationInfo(st, name, getattr(st, "data", None), cfg),) if info else ()
    if kind == "plain":
        return lambda v, st: user(fn, (v,) + extra(st), v)
    if kind == "before":
        return lambda v, st: g(user(fn, (v,) + extra(st), v), st)
    if kind == "after":
        def after(v, st):
            r = g(v, st)
            return user(fn, (r,) + extra(st), v)
        return after

    def wrap(v, st):
        def handler(x, loc=None):
            try:
                return g(x, st)
            except Invalid as e:
                raise ValidationError(name or "ValidatorCallable", e.errs) from None
        return user(fn, (v, handler) + extra(st), v)
    return wrap


def _v_default(s, cfg):
    return compile(s["schema"], cfg)


def _v_model(s, cfg):
    cls = s["cls"]
    return lambda v, st: cls.__pydantic_validate__(v, st)


def _v_seqany(s, cfg):
    """`Sequence[T]`: any sequence, rebuilt with its own type."""
    fv = compile(s["items_schema"], cfg) if "items_schema" in s else None

    def f(v, st):
        if not isinstance(v, _Sequence) or isinstance(v, (str, bytes)):
            raise bad("is_instance_of", "Input should be an instance of Sequence", v, **{"class": "Sequence"})
        r = _items(v, fv, st)
        _len_check(s, "List", v, len(r))
        return r if type(v) is list else type(v)(r) if type(v) is not range else r
    return f


def _temporal(name, cls_name, what):
    def build(s, cfg):
        import datetime
        cls = getattr(datetime, cls_name)
        strict = s.get("strict", cfg.get("strict"))
        checks = _num_checks(s)

        def f(v, st):
            if isinstance(v, cls) and not (name == "date" and isinstance(v, datetime.datetime)):
                return _check(v, checks, v)
            if st.mode == "json" or not (st.strict if st.strict is not None else strict):
                try:
                    if isinstance(v, str):
                        if name == "timedelta":
                            r = _parse_delta(v)
                        elif name == "date" and len(v) > 10:
                            r = datetime.datetime.fromisoformat(v).date()
                        elif name == "datetime" and v.lstrip("-").replace(".", "", 1).isdigit():
                            r = cls.fromtimestamp(float(v), datetime.timezone.utc)
                        else:
                            r = cls.fromisoformat(v)
                        return _check(r, checks, v)
                    if isinstance(v, (int, float)) and not isinstance(v, bool):
                        if name == "timedelta":
                            return datetime.timedelta(seconds=v)
                        if name == "datetime":
                            return cls.fromtimestamp(v, datetime.timezone.utc)
                    if name == "date" and isinstance(v, datetime.datetime):
                        return v.date()
                except ValueError:
                    raise bad(f"{'time_delta' if name == 'timedelta' else name}_parsing", f"Input should be a valid {what}, invalid format", v) from None
            raise bad(f"{'time_delta' if name == 'timedelta' else name}_type", f"Input should be a valid {what}", v)
        return f
    return build


def _parse_delta(s):
    import re
    from datetime import timedelta
    m = re.fullmatch(r"(-)?P(?:(\d+)D)?(?:T(?:(\d+)H)?(?:(\d+)M)?(?:([\d.]+)S)?)?", s)
    if m:
        sg, d, h, mi, sec = m.groups()
    else:
        m = re.fullmatch(r"(-)?(?:(\d+) days?,? )?(\d+):(\d+)(?::([\d.]+))?", s)
        if m is None:
            raise ValueError(s)
        sg, d, h, mi, sec = m.groups()
    r = timedelta(days=int(d or 0), hours=int(h or 0), minutes=int(mi or 0), seconds=float(sec or 0))
    return -r if sg else r


def _v_decimal(s, cfg):
    from decimal import Decimal, InvalidOperation
    checks = _num_checks(s)

    def f(v, st):
        if isinstance(v, Decimal):
            r = v
        elif isinstance(v, (int, float, str)) and not isinstance(v, bool):
            try:
                r = Decimal(str(v))
            except InvalidOperation:
                raise bad("decimal_parsing", "Input should be a valid decimal", v) from None
        else:
            raise bad("decimal_type", "Decimal input should be an integer, float, string or Decimal object", v)
        return _check(r, checks, v)
    return f


def _v_none(s, cfg):
    def f(v, st):
        if v is None:
            return None
        raise bad("none_required", "Input should be None", v)
    return f


def _v_callable(s, cfg):
    def f(v, st):
        if callable(v):
            return v
        raise bad("callable_type", "Input should be callable", v)
    return f


def _v_custom_error(s, cfg):
    g = compile(s["schema"], cfg)

    def f(v, st):
        try:
            return g(v, st)
        except Invalid:
            raise bad(s["error_type"], s.get("message", s["error_type"]), v) from None
    return f


def _v_mode(key_json, key_py, test):
    def build(s, cfg):
        a, b = compile(s[key_json], cfg), compile(s[key_py], cfg)
        return lambda v, st: a(v, st) if test(st, cfg) else b(v, st)
    return build


_BUILD = {
    "any": lambda s, c: lambda v, st: v, "none": _v_none, "int": _v_int, "float": _v_float, "bool": _v_bool, "str": _v_str, "bytes": _v_bytes,
    "literal": _v_literal, "enum": _v_enum, "list": _seq("list", lambda x: x, list, (tuple, set, frozenset)),
    "set": _seq("set", set, set, (list, tuple, frozenset)), "frozenset": _seq("frozenset", frozenset, frozenset, (list, tuple, set)),
    "tuple": _v_tuple, "dict": _v_dict, "nullable": _v_nullable, "union": _v_union, "tagged-union": _v_tagged, "is-instance": _v_instance,
    "is-subclass": _v_subclass, "chain": _v_chain, "function-plain": _v_function, "function-before": _v_function, "function-after": _v_function,
    "function-wrap": _v_function, "default": _v_default, "model": _v_model, "sequence": _v_seqany, "callable": _v_callable, "decimal": _v_decimal,
    "date": _temporal("date", "date", "date"), "time": _temporal("time", "time", "time"), "datetime": _temporal("datetime", "datetime", "datetime"),
    "timedelta": _temporal("timedelta", "timedelta", "timedelta"), "custom-error": _v_custom_error,
    "lax-or-strict": _v_mode("strict_schema", "lax_schema", lambda st, c: st.strict if st.strict is not None else c.get("strict")),
    "json-or-python": _v_mode("json_schema", "python_schema", lambda st, c: st.mode == "json"),
}


def compile(schema, cfg=None):
    """Validator function `(value, state) -> value` for a core schema; raises Invalid."""
    try:
        b = _BUILD[schema["type"]]
    except KeyError:
        raise SchemaError(f"unknown core schema type {schema.get('type')!r}") from None
    return b(schema, cfg or {})


class SchemaError(Exception):
    pass


# ---------------------------------------------------------------- serialisers
class SerState:
    def __init__(self, mode="python", by_alias=False, exclude_unset=False, exclude_defaults=False, exclude_none=False, round_trip=False, context=None,
                 fallback=None):
        self.mode, self.by_alias, self.exclude_unset, self.exclude_defaults = mode, by_alias, exclude_unset, exclude_defaults
        self.exclude_none, self.round_trip, self.context, self.fallback = exclude_none, round_trip, context, fallback
        self.include = self.exclude = None

    def mode_is_json(self):
        return self.mode == "json"


def used(when, v, st):
    return when == "always" or (when == "unless-none" and v is not None) or (when.startswith("json") and st.mode == "json" and (when == "json" or v is not None))


def narrow(spec, k):
    """The include/exclude specification that applies below key `k`."""
    if isinstance(spec, dict):
        r = spec.get(k, spec.get("__all__"))
        return r if isinstance(r, (dict, set)) else None
    return None


def excluded(spec, k):
    return spec is not None and ((k in spec or "__all__" in spec) and (not isinstance(spec, dict) or spec.get(k, spec.get("__all__")) in (True, ...)))


def infer(v, st, inc=None, exc=None):
    """Serialise by the runtime type of the value."""
    if v is None or type(v) in (int, str, bool):
        return v
    cls = type(v)
    f = getattr(cls, "__pydantic_serialize__", None)
    if f is not None:
        return f(v, st, cls, inc, exc)
    f = _class_serializer(cls)
    if f is not None:
        return f(v, st)
    js = st.mode == "json"
    if isinstance(v, _enum.Enum):
        return infer(v.value, st) if js else v
    if isinstance(v, (int, str)):
        return v if not js else int(v) if isinstance(v, int) else str(v)
    if isinstance(v, float):
        return v if not js or v == v and v not in (float("inf"), float("-inf")) else None
    if isinstance(v, dict):
        return {(_key(k, st) if js else infer(k, st)): infer(x, st, narrow(inc, k), narrow(exc, k)) for k, x in v.items()
                if not excluded(exc, k) and (inc is None or k in inc or "__all__" in inc)}
    if isinstance(v, (list, tuple)):
        out = [infer(x, st, narrow(inc, i), narrow(exc, i)) for i, x in enumerate(v) if not excluded(exc, i) and (inc is None or i in inc or "__all__" in inc)]
        return out if js or cls is list else tuple(out) if not hasattr(v, "_fields") else cls(*out)
    if isinstance(v, (set, frozenset)):
        out = [infer(x, st) for x in v]
        return out if js else cls(out)
    if hasattr(cls, "__dataclass_fields__"):
        import dataclasses
        return {f.name: infer(getattr(v, f.name), st) for f in dataclasses.fields(v) if f.repr or True}
    if not js:
        return v
    if isinstance(v, (bytes, bytearray)):
        try:
            return bytes(v).decode()
        except UnicodeDecodeError as e:
            raise PydanticSerializationError(f"Error serializing to JSON: invalid utf-8 sequence of 1 bytes from index {e.start}") from None
    if hasattr(v, "isoformat"):
        s = v.isoformat()
        return s[:-6] + "Z" if s.endswith("+00:00") else s
    if cls.__name__ == "timedelta":
        return _delta_iso(v)
    if cls.__name__ in ("Decimal", "UUID") or hasattr(v, "__fspath__") or cls.__module__ == "ipaddress":
        return str(v)
    if hasattr(v, "__iter__") and hasattr(v, "__next__") or isinstance(v, _Sequence):
        return [infer(x, st) for x in v]
    if hasattr(v, "pattern"):
        return v.pattern
    if st.fallback is not None:
        return infer(st.fallback(v), st)
    raise PydanticSerializationError(f"Unable to serialize unknown type: {cls!r}")


def _delta_iso(d):
    t = d.total_seconds()
    s = "-" if t < 0 else ""
    d = abs(d)
    h, r = divmod(d.seconds, 3600)
    m, sec = divmod(r, 60)
    out = "P" + (f"{d.days}D" if d.days else "")
    tm = (f"{h}H" if h else "") + (f"{m}M" if m else "") + (f"{sec}" + (f".{d.microseconds:06d}".rstrip("0") if d.microseconds else "") + "S" if sec or d.microseconds else "")
    return s + out + ("T" + tm if tm else "") if d else "PT0S"


def _key(k, st):
    if k is None:
        return "None"
    if k is True or k is False:
        return "true" if k else "false"
    r = infer(k, st)
    return r if isinstance(r, str) else ",".join(map(str, r)) if isinstance(r, list) else str(r)


_class_ser = {}


def _class_serializer(cls):
    """Serialiser declared through `__get_pydantic_core_schema__` of a non-model class."""
    if cls in _class_ser:
        return _class_ser[cls]
    f = None
    if hasattr(cls, "__get_pydantic_core_schema__"):
        import pydantic
        f = serializer(pydantic._gen(cls, {}, {}))
    _class_ser[cls] = f
    return f


def serializer(s):
    """Function `(value, state) -> data` for schemas that customise serialisation, else None."""
    ser = s.get("serialization")
    if ser is not None and "function" in ser:
        fn, when, info = ser["function"], ser.get("when_used", "always"), ser.get("info")
        inner = serializer({k: v for k, v in s.items() if k != "serialization"}) or infer

        def f(v, st):
            if not used(when, v, st):
                return inner(v, st)
            args = (v,) if ser["type"] == "function-plain" else (v, lambda x, i=None: inner(x, st))
            r = fn(*args, st) if info else fn(*args)
            return infer(r, st) if st.mode == "json" else r
        return f
    t = s["type"]
    if t == "model":
        cls = s["cls"]

        def f(v, st):
            return type(v).__pydantic_serialize__(v, st, cls, None, None) if isinstance(v, cls) else infer(v, st)
        return None
    if t in ("nullable", "default", "function-before", "function-after", "function-wrap", "custom-error"):
        g = serializer(s["schema"])
        return g and (lambda v, st: None if v is None else g(v, st))
    if t in ("list", "set", "frozenset", "sequence") and "items_schema" in s:
        g = serializer(s["items_schema"])
        return g and (lambda v, st: [g(x, st) for x in v] if st.mode == "json" or not isinstance(v, (tuple, set, frozenset)) else type(v)(g(x, st) for x in v))
    if t == "tuple" and s.get("variadic_item_index") == 0 and len(s["items_schema"]) == 1:
        g = serializer(s["items_schema"][0])
        return g and (lambda v, st: (list if st.mode == "json" else tuple)(g(x, st) for x in v))
    if t == "dict":
        a = serializer(s["keys_schema"]) if "keys_schema" in s else None
        b = serializer(s["values_schema"]) if "values_schema" in s else None
        if a or b:
            return lambda v, st: {(a(k, st) if a else _key(k, st) if st.mode == "json" else infer(k, st)): (b or infer)(x, st) for k, x in v.items()}
    if t == "chain":
        return serializer(s["steps"][-1])
    return None


def to_jsonable_python(v, **kw):
    kw.pop("indent", None)
    return infer(v, SerState("json", **{k: x for k, x in kw.items() if k in ("by_alias", "exclude_none", "context", "fallback")}))


def to_json(v, *, indent=None, **kw):
    return _json.dumps(to_jsonable_python(v, **kw), indent=indent, separators=None if indent else (",", ":"), ensure_ascii=False).encode()


def from_json(data, **kw):
    return _json.loads(data)


class SchemaValidator:
    def __init__(self, schema, config=None):
        self._f = compile(schema, config or {})
        self.title = schema.get("title") or label(schema)

    def validate_python(self, v, *, strict=None, context=None, **kw):
        try:
            return self._f(v, State(strict, "python", context))
        except Invalid as e:
            raise ValidationError(self.title, e.errs) from None

    def validate_json(self, v, *, strict=None, context=None, **kw):
        try:
            return self._f(_json.loads(v), State(strict, "json", context))
        except Invalid as e:
            raise ValidationError(self.title, e.errs) from None


class SchemaSerializer:
    def __init__(self, schema, config=None):
        self._f = serializer(schema) or infer

    def to_python(self, v, *, mode="python", **kw):
        return self._f(v, SerState(mode))

    def to_json(self, v, *, indent=None, **kw):
        return _json.dumps(self._f(v, SerState("json")), indent=indent, separators=None if indent else (",", ":"), ensure_ascii=False).encode()


class ArgsKwargs:
    def __init__(self, args, kwargs=None):
        self.args, self.kwargs = args, kwargs


class Url(str):
    pass


MultiHostUrl = Url
