"""Validation and serialisation engine working on core schemas."""
import datetime as _datetime
import enum as _enum
import json as _json
import sys as _sys
import types as _types
from collections.abc import Mapping as _Mapping, Sequence as _Sequence
from pydantic_core import core_schema
from pydantic_core.core_schema import CoreSchema, CoreConfig, ValidationInfo

__version__ = "2.50.5"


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


_KNOWN = {"greater_than": "Input should be greater than {gt}", "greater_than_equal": "Input should be greater than or equal to {ge}",
          "less_than": "Input should be less than {lt}", "less_than_equal": "Input should be less than or equal to {le}",
          "multiple_of": "Input should be a multiple of {multiple_of}", "int_type": "Input should be a valid integer", "string_type": "Input should be a valid string",
          "missing": "Field required", "finite_number": "Input should be a finite number"}


class PydanticKnownError(ValueError):
    def __init__(self, error_type, context=None):
        if error_type not in _KNOWN:
            raise NotImplementedError(f"PydanticKnownError({error_type!r})")
        self.type, self.context = error_type, context

    def message(self):
        return _KNOWN[self.type].format(**(self.context or {}))
    __str__ = message


def _short(v):
    s = repr(v).encode("utf-8", "replace")
    return s.decode() if len(s) <= 50 else s[:25].decode("utf-8", "ignore") + "..." + s[-24:].decode("utf-8", "ignore")


class ValidationError(ValueError):
    def __init__(self, title, errs):
        self.title = title
        self._errs = errs
        self.args = ()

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
        return to_json([{**e, "ctx": {**e["ctx"], "error": str(e["ctx"]["error"])}} if "error" in e.get("ctx", ()) else e for e in self.errors(**kw)],
                       indent=indent, fallback=repr).decode()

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
    return f"https://errors.pydantic.dev/2.14/v/{t}"


class Invalid(Exception):
    """Line errors on their way up to the entry point."""

    def __init__(self, errs):
        self.errs = errs


def bad(type_, msg, value, **ctx):
    e = {"type": type_, "loc": (), "msg": msg, "input": value}
    if ctx:
        e["ctx"] = ctx
    return Invalid([e])


def _loc(k):
    """A key of a dictionary in the place of an error."""
    return int(k) if isinstance(k, int) else str.__str__(k) if isinstance(k, str) else repr(k)


def at(loc, errs):
    for e in errs:
        e["loc"] = (loc,) + e["loc"]
    return errs


class State:
    """`exact`: how well the value fits, for unions: 2 as it is, 1 what strict mode takes too, 0 converted; `count`: the fields given to models."""
    __slots__ = ("strict", "mode", "context", "attrs", "exact", "count", "key")

    def __init__(self, strict=None, mode="python", context=None, attrs=None):
        self.strict, self.mode, self.context, self.attrs, self.exact, self.count = strict, mode, context, attrs, 2, None
        self.key = False  # is this a key in JSON? There a text is a number for strict mode too


def user(f, args, value):
    """Call user code, turning its ValueError and AssertionError into validation errors."""
    try:
        return f(*args)
    except ValidationError as e:
        raise Invalid([dict(x) for x in e._errs]) from None
    except PydanticCustomError as e:
        raise bad(e.type, e.message(), value, **(e.context or {})) from None
    except PydanticKnownError as e:
        raise bad(e.type, e.message(), value, **(e.context or {})) from None
    except ValueError as e:
        raise bad("value_error", f"Value error, {e}", value, error=e) from None
    except AssertionError as e:
        raise bad("assertion_error", f"Assertion failed, {e}" if e.args else "Assertion failed, ", value, error=e) from None


# ---------------------------------------------------------------- validators
def _plural(n, w):
    return f"{n} {w}" + ("" if n == 1 else "s")


def _num_checks(s, typ=None):
    """The bounds of a schema; those of an `int` or a `float` are kept as such numbers."""
    try:
        s = {k: typ(s[k]) for k in ("gt", "ge", "lt", "le", "multiple_of") if s.get(k) is not None} if typ else s
    except (TypeError, ValueError) as e:
        raise SchemaError(f"Error building \"{typ.__name__}\" validator:\n  {type(e).__name__}: {e}") from None
    out = []
    for k, op, code, text in (("gt", lambda v, b: v > b, "greater_than", "greater than"), ("ge", lambda v, b: v >= b, "greater_than_equal", "greater than or equal to"),
                             ("lt", lambda v, b: v < b, "less_than", "less than"), ("le", lambda v, b: v <= b, "less_than_equal", "less than or equal to"),
                             ("multiple_of", lambda v, b: v % b == 0, "multiple_of", "a multiple of")):
        if k in s:
            out.append((op, s[k], code, f"Input should be {text} {_rust(s[k])}", k))
    return out


def _rust(x):
    """A bound as Rust writes it: 1.0 is `1`, and there are no exponents; dates are in ISO 8601, durations in words."""
    if isinstance(x, _datetime.timedelta):
        parts = [(x.days, "day"), (x.seconds // 3600, "hour"), (x.seconds // 60 % 60, "minute"), (x.seconds % 60, "second"), (x.microseconds, "microsecond")]
        return " and ".join([_plural(n, w) for n, w in parts if n]) or "0 seconds"
    if isinstance(x, (_datetime.date, _datetime.time)):
        t = x.isoformat()
        return t[:-6] + "Z" if t.endswith("+00:00") else t
    if not isinstance(x, float) or x != x or x in (float("inf"), float("-inf")):
        return str(x)
    if x == int(x):
        return "-0" if str(x) == "-0.0" else str(int(x)) if abs(x) < 1e16 else _expanded(x)
    return _expanded(x) if "e" in repr(x) else repr(x)


def _expanded(x):
    from decimal import Decimal
    return format(Decimal(repr(x)), "f")


def _check(v, checks, raw):
    for op, b, typ, msg, k in checks:
        if not op(v, b):
            raise bad(typ, msg, raw, **{k: b})
    return v


def _is_decimal(v):
    d = _sys.modules.get("decimal")
    return d is not None and isinstance(v, d.Decimal)


def _is_number(v):
    """Does `float` take the value as a number?"""
    t = type(v)
    return hasattr(t, "__float__") or hasattr(t, "__index__")


_WHITE = "\t\n\x0b\x0c\r \x85\xa0\u1680\u2000\u2001\u2002\u2003\u2004\u2005\u2006\u2007\u2008\u2009\u200a\u2028\u2029\u202f\u205f\u3000"


def _number_of(v, whole):
    """The text of a number for `int` or `float`: ASCII, and `_` only between digits."""
    t = (v if isinstance(v, str) else v.decode()).strip(_WHITE)
    if "_" in t:
        if "__" in t or t[0] == "_" or t[-1] == "_":
            raise ValueError
        import re
        if not re.fullmatch(r"[+-]?\d+(_\d+)*(\.(\d+(_\d+)*)?)?" + ("" if whole else r"([eE][+-]?\d+)?"), t):
            if t[0] != "0":
                float(t.replace("_", ""))
            raise NotImplementedError(f"the number {t!r}")
    if not t.isascii() or t[:1] in "\x1c\x1d\x1e\x1f" or t[-1:] in "\x1c\x1d\x1e\x1f":
        raise ValueError
    return t


def _enum_value(v):
    """The value of an enumeration member, where lax mode takes it for a number or a text."""
    v = v.value
    if type(v) not in (int, str, float):
        raise NotImplementedError("a member of an enumeration whose value is not a number or a text")
    return v


def _v_int(s, cfg):
    strict = s.get("strict", cfg.get("strict"))
    for k in ("gt", "ge", "lt", "le", "multiple_of"):
        if isinstance(s.get(k), (int, float)) and s[k] != int(s[k]):
            raise SchemaError(f"Error building \"int\" validator:\n  ValueError: '{k}' must be coercible to an integer")
    checks = _num_checks(s, int)

    def f(v, st):
        if type(v) is int:
            return _check(v, checks, v) if checks else v
        if isinstance(v, int) and not isinstance(v, bool):
            st.exact = min(st.exact, 1)
            r = int(v)
        elif (st.strict if st.strict is not None else strict) and not (st.key and isinstance(v, str)):
            raise bad("int_type", "Input should be a valid integer", v)
        elif isinstance(v, bool):
            st.exact = 0
            r = int(v)
        elif isinstance(v, float) or _is_decimal(v) or _is_number(v) and not isinstance(v, str):
            st.exact = 0
            raw = v
            v = v if isinstance(v, float) or _is_decimal(v) else float(v)
            if v != v or v in (float("inf"), float("-inf")):
                raise bad("finite_number", "Input should be a finite number", raw)
            if v != int(v):
                raise bad("int_from_float", "Input should be a valid integer, got a number with a fractional part", raw)
            if not -2**63 < v < 2**63 and isinstance(v, float):
                raise bad("int_parsing_size", "Unable to parse input string as an integer, exceeded maximum size", raw)
            r, v = int(v), raw
        elif isinstance(v, (str, bytes)):
            st.exact = 0
            try:
                t = _number_of(v, True)
                a, dot, b = t.partition(".")
                t = a if a and b and not b.strip("0") else t
                if len(t) > 4300 and (n := t.lstrip("+-")).isdigit():
                    n = n.lstrip("0") or "0"
                    if len(n) > 4300:
                        raise bad("int_parsing_size", "Unable to parse input string as an integer, exceeded maximum size", v)
                    t = "-" * (t[0] == "-") + n
                r = int(t)
            except ValueError:
                raise bad("int_parsing", "Input should be a valid integer, unable to parse string as an integer", v) from None
        elif isinstance(v, _enum.Enum):
            if type(v.value) is not int:
                raise NotImplementedError("a member of an enumeration, whose value is not an integer, as an integer")
            st.exact = 0
            r = v.value
        else:
            raise bad("int_type", "Input should be a valid integer", v)
        return _check(r, checks, v) if checks else r
    return f


def _v_float(s, cfg):
    strict = s.get("strict", cfg.get("strict"))
    checks = _num_checks(s, float)

    def multiple(v, b):
        r, few = abs(v) % b, abs(v) / 1e9
        return r <= few or abs(r - b) <= few
    checks = [(multiple, *c[1:]) if c[-1] == "multiple_of" else c for c in checks]
    inf = s.get("allow_inf_nan", cfg.get("allow_inf_nan", True))

    def f(v, st):
        if type(v) is float:
            r = v
        elif _is_number(v) and not isinstance(v, (bool, str)):
            st.exact = min(st.exact, 1)
            r = float(v)
        elif (st.strict if st.strict is not None else strict) and not (st.key and isinstance(v, str)):
            raise bad("float_type", "Input should be a valid number", v)
        elif isinstance(v, (str, bytes)):
            st.exact = 0
            try:
                r = float(_number_of(v, False))
            except ValueError:
                raise bad("float_parsing", "Input should be a valid number, unable to parse string as a number", v) from None
        elif isinstance(v, bool):
            st.exact = 0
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
        if st.key or not (st.strict if st.strict is not None else strict):
            st.exact = 0
            k = v
            if isinstance(v, bytes):
                try:
                    k = v.decode()
                except UnicodeDecodeError:
                    raise bad("bool_parsing", "Input should be a valid boolean, unable to interpret input", v) from None
            if not isinstance(v, (int, float, str)) and _is_number(v):
                k = float(v)
            if isinstance(k, (int, float, str)):
                k = k.lower() if isinstance(k, str) else k
                if k in _TRUE:
                    return True
                if k in _FALSE:
                    return False
                if isinstance(k, float) and not k.is_integer() or not isinstance(k, str) and not (-2**63 if isinstance(k, int) else 1 - 2**63) <= k < 2**63:
                    raise bad("bool_type", "Input should be a valid boolean", v)
                raise bad("bool_parsing", "Input should be a valid boolean, unable to interpret input", v)
        raise bad("bool_type", "Input should be a valid boolean", v)
    return f


def _v_str(s, cfg):
    strict = s.get("strict", cfg.get("strict"))
    lo, hi, pat = s.get("min_length", cfg.get("str_min_length")), s.get("max_length", cfg.get("str_max_length")), s.get("pattern")
    strip = s.get("strip_whitespace", cfg.get("str_strip_whitespace"))
    lower, upper = s.get("to_lower", cfg.get("str_to_lower")), s.get("to_upper", cfg.get("str_to_upper"))
    numbers = s.get("coerce_numbers_to_str", cfg.get("coerce_numbers_to_str"))
    if pat is not None:
        import re
        rx = pat if not isinstance(pat, str) else re.compile(pat) if cfg.get("regex_engine") == "python-re" else _regex(pat)

    def f(v, st):
        if type(v) is str:
            r = v
            if st.mode == "json" and st.exact == 2:
                st.exact = 1  # a text may be there for a date, bytes…
        elif isinstance(v, str):
            st.exact = min(st.exact, 1)
            r = str.__str__(v) if not isinstance(v, _enum.Enum) else str(v.value)
        elif st.strict if st.strict is not None else strict:
            raise bad("string_type", "Input should be a valid string", v)
        elif isinstance(v, (bytes, bytearray)):
            st.exact = 0
            try:
                r = bytes(v).decode()
            except UnicodeDecodeError:
                raise bad("string_unicode", "Input should be a valid string, unable to parse raw data as a unicode string", v) from None
        elif isinstance(v, _enum.Enum):
            st.exact = 0
            r = str(_enum_value(v))
        elif numbers and (isinstance(v, (int, float)) and not isinstance(v, bool) or _is_decimal(v)):
            st.exact = 0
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


_SPACE = r"\t-\r \x85\xa0\u1680\u2000-\u200a\u2028\u2029\u202f\u205f\u3000"


class _regex:
    """A pattern in the syntax of Rust's `regex`, run by `re`: what the two read in another way is translated or refused."""

    def __init__(self, p):
        import re
        out, i, inside = [], 0, False
        self.ascii = False  # does the pattern hold something that is only known to be the same for ASCII?

        def no():
            raise NotImplementedError(f"the pattern {p!r}, which Rust's regular expressions may read in another way")
        while i < len(p):
            c = p[i]
            two = p[i:i + 2]
            if c == "\\":
                e = p[i + 1:i + 2]
                if e.isdigit():
                    raise SchemaError(f"regex parse error: backreferences are not supported: {p}")
                if e in ("s", "S"):
                    if inside and e == "S":
                        no()
                    two = _SPACE if inside else f"[{'^' if e == 'S' else ''}{_SPACE}]"
                elif e in ("w", "W", "b", "B"):
                    if inside and e in "bB":
                        no()
                    self.ascii = True
                elif e == "z" and not inside:
                    two = r"\Z"
                elif e == "x" and not re.match("[0-9A-Fa-f]{2}", p[i + 2:]) or not (e in ("d", "D", "n", "t", "r", "f", "v", "x") or e == "A" and not inside or
                                                                                      e and e.isascii() and not e.isalnum() and e not in "<> "):
                    no()
                out.append(two)
                i += 2
                continue
            if inside:
                if c == "[" or two in ("&&", "--", "~~"):
                    no()
                if c == "]" and i > first:
                    inside = False
            elif c == "[":
                inside = True
                first = i + (2 if p[i + 1:i + 2] == "^" else 1)
            elif c == "$":
                c = r"\Z"
            elif c == "{" and not re.match(r"\{\d+(,\d*)?\}", p[i:]):
                no()
            elif c == "+" and i and p[i - 1] in "+*?}" and out[-1] == p[i - 1]:
                no()
            elif two == "(?":
                if re.match(r"\(\?<?[=!]", p[i:]):
                    raise SchemaError(f"regex parse error: look-around, including look-ahead and look-behind, is not supported: {p}")
                if p.startswith("(?i)") and i == 0:
                    self.ascii = True
                elif not re.match(r"\(\?(:|P<)", p[i:]):
                    no()
            out.append(c)
            i += 1
        self.pattern = p
        try:
            self.find = re.compile("".join(out)).search
        except re.error as e:
            raise SchemaError(f"regex parse error: {p}: {e}") from None

    def search(self, t):
        if self.ascii and not t.isascii():
            raise NotImplementedError(f"the pattern {self.pattern!r} on a text that is not ASCII")
        return self.find(t)


def _v_bytes(s, cfg):
    strict = s.get("strict", cfg.get("strict"))
    lo, hi = s.get("min_length"), s.get("max_length")

    def f(v, st):
        if isinstance(v, bytes):
            r = v
        elif isinstance(v, (str, bytearray)) and (st.mode == "json" or not (st.strict if st.strict is not None else strict)):
            st.exact = min(st.exact, st.mode == "json")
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
    text = _or(exp)
    equal = {}  # the last of the equal ones, as in Rust
    for x in exp:
        try:
            equal[x] = x
        except TypeError:
            raise NotImplementedError(f"the literal {x!r}") from None

    def f(v, st):
        for x in exp:
            if type(x) is type(v) and x == v:
                return x
        try:
            if v in equal:
                return equal[v]
        except TypeError:
            pass
        if type(v) is int and not -2**63 <= v < 2**63 and any(type(x) is int for x in exp):
            raise bad("int_parsing_size", "Unable to parse input string as an integer, exceeded maximum size", v)
        raise bad("literal_error", f"Input should be {text}", v, expected=text)
    return f


def _v_enum(s, cfg):
    cls = s["cls"]
    strict = s.get("strict", cfg.get("strict"))
    use = cfg.get("use_enum_values")
    text = _or([m.value for m in cls])
    number = _v_int({"strict": False}, {}) if issubclass(cls, int) else _v_float({"strict": False}, {}) if issubclass(cls, float) else None

    def f(v, st):
        if isinstance(v, cls):
            r = v
        elif st.mode != "json" and (st.strict if st.strict is not None else strict):
            raise bad("is_instance_of", f"Input should be an instance of {cls.__name__}", v, **{"class": cls.__name__})
        else:
            st.exact = 0
            try:
                r = cls(v.decode() if isinstance(v, bytes) and issubclass(cls, str) else v)
            except (ValueError, TypeError):
                r = None
            if r is None and isinstance(v, _enum.Enum) and issubclass(cls, (int, str)):
                try:
                    w = str(v.value) if issubclass(cls, str) else int(v.value) if isinstance(v, str) else v.value
                except ValueError:
                    raise bad("enum", f"Input should be {text}", v, expected=text) from None
                r = next((m for m in cls if m.value == w), None)
                if r is None and issubclass(cls, int):
                    raise bad("int_parsing_size", "Unable to parse input string as an integer, exceeded maximum size", v)
            if r is None and number is not None and (st.key or st.strict is not True) and not isinstance(v, _enum.Enum):
                try:
                    r = number(v, State(False))
                    r = cls(r)
                except (Invalid, ValueError):
                    if type(r) is int and not -2**63 <= r < 2**63:
                        raise bad("int_parsing_size", "Unable to parse input string as an integer, exceeded maximum size", v) from None
                    r = None
            if r is None and type(v) is int and not -2**63 <= v < 2**63 and issubclass(cls, int):
                raise bad("int_parsing_size", "Unable to parse input string as an integer, exceeded maximum size", v)
            if r is None:
                raise bad("enum", f"Input should be {text}", v, expected=text)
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


def _len_checked(s):
    for k in ("min_length", "max_length"):
        n = s.get(k)
        if n is not None and (type(n) is not int or n < 0):
            raise SchemaError(f"Error building \"{s['type']}\" validator:\n  " + (
                f"TypeError: '{type(n).__name__}' object cannot be interpreted as an integer" if type(n) is not int else "OverflowError: can't convert negative int to unsigned"))


def _len_check(s, what, raw, n):
    lo, hi = s.get("min_length"), s.get("max_length")
    if lo is not None and n < lo:
        raise bad("too_short", f"{what} should have at least {_plural(lo, 'item')} after validation, not {n}", raw, field_type=what, min_length=lo, actual_length=n)
    if hi is not None and n > hi:
        n = None if what in ("Set", "Frozenset") else n  # known only up to the first too many
        raise bad("too_long", f"{what} should have at most {_plural(hi, 'item')} after validation, not {n or 'more'}", raw, field_type=what, max_length=hi, actual_length=n)


def _iterable(v):
    """What lax mode takes for a list, a tuple or a set."""
    return isinstance(v, (list, tuple, set, frozenset)) or not isinstance(v, (str, bytes, bytearray, dict, _Mapping)) and hasattr(v, "__iter__") and (
        not isinstance(v, type))


def _seq(name, conv, own):
    code = "frozen_set_type" if name == "frozenset" else f"{name}_type"
    what = {"frozenset": "Frozenset"}.get(name, name.capitalize())

    def build(s, cfg):
        strict = s.get("strict", cfg.get("strict"))
        fv = compile(s["items_schema"], cfg) if "items_schema" in s else None
        if name == "list" and fv is not None and s["items_schema"]["type"] == "any":
            fv = None
        hi = s.get("max_length")

        def f(v, st):
            if not isinstance(v, own):
                if st.mode == "json":
                    if not isinstance(v, list):
                        raise bad(code, "Input should be a valid array", v)
                    st.exact = min(st.exact, 1)
                elif (st.strict if st.strict is not None else strict) or not _iterable(v):
                    raise bad(code, f"Input should be a valid {name}", v)
                else:
                    st.exact = 0
            if hi is not None and name == "list" and hasattr(v, "__len__") and len(v) > hi:
                # known before the items are looked at
                _len_check(s, what, v, len(v))
            r = conv(_items(v, fv, st))
            if r and fv is None and name != "list" and st.exact == 2:
                st.exact = 1  # as with items of any type
            _len_check(s, what, v, len(r))
            return r
        return f
    return build


def _v_tuple(s, cfg):
    strict = s.get("strict", cfg.get("strict"))
    its = [compile(x, cfg) for x in s["items_schema"]]
    var = s.get("variadic_item_index")

    def f(v, st):
        if not isinstance(v, tuple):
            if st.mode == "json":
                if not isinstance(v, list):
                    raise bad("tuple_type", "Input should be a valid array", v)
                st.exact = min(st.exact, 1)
            elif (st.strict if st.strict is not None else strict) or not _iterable(v):
                raise bad("tuple_type", "Input should be a valid tuple", v)
            else:
                st.exact = 0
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
            raise bad("dict_type", "Input should be an object" if st.mode == "json" else "Input should be a valid dictionary", v)
        out = {}
        errs = []
        if v and (fk is None or fv is None):
            st.exact = min(st.exact, 1)
        for k, x in v.items():
            k2, x2 = k, x
            if fk is not None:
                old = st.key
                st.key = st.mode == "json"
                try:
                    k2 = fk(k, st)
                except Invalid as e:
                    errs += at(_loc(k), at("[key]", e.errs))
                finally:
                    st.key = old
            if fv is not None:
                try:
                    x2 = fv(x, st)
                except Invalid as e:
                    errs += at(_loc(k), e.errs)
            out[k2] = x2
        if errs:
            raise Invalid(errs)
        _len_check(s, "Dictionary", v, len(out))
        return out
    return f


def _v_nullable(s, cfg):
    g = compile(s["schema"], cfg)
    return lambda v, st: None if v is None else g(v, st)


def title(s):
    """The title of the errors of a schema."""
    return label(s)


def label(s, cfg={}):
    """Name of a schema in the title and the locations of errors."""
    t = s["type"]
    name = lambda x: label(x, cfg)
    go = lambda k: name(s[k]) if k in s else "any"
    if t in ("model", "dataclass", "typed-dict", "named-tuple"):
        return s["cls"].__name__
    if t == "enum":
        c = s["cls"]
        return f"{'int-' if issubclass(c, int) else 'str-' if issubclass(c, str) else 'float-' if issubclass(c, float) else ''}enum[{c.__name__}]"
    if t in ("is-instance", "is-subclass"):
        return f"{t}[{s['cls'].__name__}]"
    if t in ("list", "set", "frozenset", "deque"):
        return f"{t}[{go('items_schema')}]"
    if t == "sequence":
        i = go("items_schema")
        return f"json-or-python[json=list[{i}],python=chain[is-instance[Sequence],function-wrap[sequence_validator()]]]"
    if t in ("dict", "ordered-dict"):
        return f"{t}[{go('keys_schema')},{go('values_schema')}]"
    if t == "tuple":
        return f"tuple[{', '.join(map(name, s['items_schema']))}{', ...' if s.get('variadic_item_index') is not None else ''}]"
    if t == "literal":
        return f"literal[{','.join(map(repr, s['expected']))}]"
    if t == "nullable":
        return f"nullable[{name(s['schema'])}]"
    if t == "chain":
        return f"chain[{','.join(map(name, s['steps']))}]"
    if t == "union":
        return f"union[{','.join(c[1] if isinstance(c, tuple) else name(c) for c in s['choices'])}]"
    if t == "tagged-union":
        return f"tagged-union[{','.join(map(name, s['choices'].values()))}]"
    if t.startswith("function-"):
        n = getattr(s["function"], "__name__", repr(s["function"]))
        return f"{t}[{n}()]" if "schema" not in s else f"{t}[{n}(), {name(s['schema'])}]"
    if t == "type":
        return "custom-error[is-instance[type]]"
    if t == "later":
        return s["cls"].__name__
    if t in ("default", "custom-error", "json"):
        return f"{t}[{name(s['schema'])}]"
    if t in ("int", "float", "str", "bytes") and any(k not in ("type", "strict", "serialization", "js", "allow_inf_nan", "coerce_numbers_to_str") for k in s) or t == "str" and any(
            cfg.get(k) for k in ("str_strip_whitespace", "str_to_lower", "str_to_upper")) or t == "str" and any(
            cfg.get(k) is not None for k in ("str_min_length", "str_max_length")):
        return f"constrained-{t}"
    return t


def _v_union(s, cfg):
    cs = [c[0] if isinstance(c, tuple) else c for c in s["choices"]]
    fs = [compile(c, cfg) for c in cs]
    labels = [c[1] if isinstance(c, tuple) else label(c, cfg) for c in s["choices"]]

    def left_to_right(v, st):
        errs = []
        for c, g, l in zip(cs, fs, labels):
            old = st.exact
            try:
                return g(v, st)
            except Invalid as e:
                errs += at(l, e.errs)
                if c["type"] not in ("date", "datetime"):  # these two try twice, the second time as a conversion
                    st.exact = old
        raise Invalid(errs)
    if s.get("mode") == "left_to_right":
        return left_to_right

    def smart(v, st):
        """The choice that fits as it is; without one, that which has the most fields given, then that which converts the least."""
        old, count = st.exact, st.count
        best = None
        errs = []
        try:
            for g, l in zip(fs, labels):
                st.exact, st.count = 2, None
                try:
                    r = g(v, st)
                except Invalid as e:
                    if best is None:
                        errs += at(l, e.errs)
                    continue
                e, c = st.exact, st.count
                if e == 2 and c is None:
                    best = r, e, c
                    break
                if best is None or (best[2] < c if best[2] is not None and c is not None and best[2] != c else best[1] < e):
                    best = r, e, c
        finally:
            st.exact, st.count = old, count
        if best is None:
            raise Invalid(errs)
        r, e, c = best
        st.exact = min(old, e)
        if c is not None:
            st.count = (count or 0) + c
        return r
    return smart


def _v_tagged(s, cfg):
    fs = {k: compile(c, cfg) for k, c in s["choices"].items()}
    d = s["discriminator"]
    keys = s.get("keys", (d,))
    if not callable(d) and not isinstance(d, str):
        raise NotImplementedError(f"the discriminator {d!r}")
    shown = f"{d.__name__}()" if callable(d) else " | ".join(map(repr, keys))

    def f(v, st):
        tag = PydanticUndefined
        if callable(d):
            tag = d(v)
        elif isinstance(v, dict):
            for k in keys:
                if k in v:
                    tag = v[k]
                    break
        elif st.mode == "json":
            raise bad("dict_type", "Input should be an object", v)
        elif type(v) is tuple and len(v) == 2 and isinstance(v[1], dict):
            raise NotImplementedError("a pair (object, dictionary) for a union with a discriminator")
        elif type(v).__module__ not in ("builtins", "datetime", "collections"):
            tag = getattr(v, d, PydanticUndefined)
        else:
            raise bad("model_attributes_type", "Input should be a valid dictionary or object to extract fields from", v)
        if tag is PydanticUndefined or tag is None and None not in fs:
            raise bad("union_tag_not_found", f"Unable to extract tag using discriminator {shown}", v, discriminator=shown)
        if isinstance(tag, _enum.Enum) and tag not in fs:
            tag = tag.value
        try:
            known = tag in fs
        except TypeError:
            known = False
        if not known:
            exp = ", ".join(repr(k) for k in fs)
            raise bad("union_tag_invalid", f"Input tag '{tag}' found using {shown} does not match any of the expected tags: {exp}", v,
                      discriminator=shown, tag=str(tag), expected_tags=exp)
        try:
            return fs[tag](v, st)
        except Invalid as e:
            raise Invalid(at(tag, e.errs)) from None
    return f


def _v_instance(s, cfg):
    cls = s["cls"]
    name = s.get("cls_repr") or getattr(cls, "__name__", repr(cls))

    def f(v, st):
        if st.mode == "json":
            raise bad("needs_python_object", "Cannot check `isinstance` when validating from json, use a JsonOrPython validator instead.", v, method_name="isinstance")
        if isinstance(v, cls):
            return v
        raise bad("is_instance_of", f"Input should be an instance of {name}", v, **{"class": name})
    return f


def _v_own(s, cfg):
    return s["function"]


def _v_later(s, cfg):
    """A class inside its own schema."""
    g = None

    def f(v, st):
        nonlocal g
        if g is None:
            g = compile(s["of"], cfg)
        return g(v, st)
    return f


def _v_json(s, cfg):
    g = compile(s["schema"], cfg)

    def f(v, st):
        if not isinstance(v, (str, bytes, bytearray)):
            raise bad("json_type", "JSON input should be string, bytes or bytearray", v)
        x = parse_json(v)
        mode, st.mode = st.mode, "json"
        try:
            return g(x, st)
        finally:
            st.mode = mode
    return f


def _v_type(s, cfg):
    def f(v, st):
        if isinstance(v, type):
            return v
        raise bad("is_type", "Input should be a type", v)
    return f


def _v_subclass(s, cfg):
    cls = s["cls"]

    def f(v, st):
        if st.mode == "json":
            raise bad("needs_python_object", "Cannot check `issubclass` when validating from json, use a JsonOrPython validator instead.", v, method_name="issubclass")
        if isinstance(v, type) and issubclass(v, cls):
            return v
        raise bad("is_subclass_of", f"Input should be a subclass of {cls.__name__}", v, **{"class": cls.__name__})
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
    g = _BUILD["list"]({**s, "type": "list"}, cfg)

    def f(v, st):
        if st.mode == "json":
            return g(v, st)
        if not isinstance(v, _Sequence):
            raise bad("is_instance_of", "Input should be an instance of Sequence", v, **{"class": "Sequence"})
        if isinstance(v, (str, bytes)):
            raise bad("sequence_str", f"'{type(v).__name__}' instances are not allowed as a Sequence value", v, type_name=type(v).__name__)
        r = g(list(v) if type(v) is tuple else v, st)
        return r if isinstance(v, (list, range)) and type(v) in (list, range) else type(v)(r)
    return f


def _v_deque(s, cfg):
    from collections import deque
    g = _BUILD["list"]({**s, "type": "list"}, cfg)
    strict = s.get("strict", cfg.get("strict"))

    def f(v, st):
        if not isinstance(v, deque):
            if st.mode == "json":
                if not isinstance(v, list):
                    raise bad("deque_type", "Input should be a valid array", v)
                st.exact = min(st.exact, 1)
            elif (st.strict if st.strict is not None else strict) or not _iterable(v):
                raise bad("deque_type", "Input should be a valid deque", v)
            else:
                st.exact = 0
        return deque(g(list(v), st), getattr(v, "maxlen", None))
    return f


def _v_odict(s, cfg):
    from collections import OrderedDict
    g = _v_dict(s, cfg)
    strict = s.get("strict", cfg.get("strict"))

    def f(v, st):
        if not isinstance(v, OrderedDict) and (not isinstance(v, _Mapping) or st.mode != "json" and (st.strict if st.strict is not None else strict)):
            raise bad("ordered_dict_type", "Input should be an object" if st.mode == "json" else "Input should be a valid OrderedDict", v)
        if type(v) is not OrderedDict:
            st.exact = min(st.exact, st.mode == "json")
        return OrderedDict(g(v, st))
    return f


class TzInfo(_datetime.tzinfo):
    """The offset of a date that was read from a text or a number."""

    def __init__(self, seconds=0):
        self._s = int(seconds)

    def utcoffset(self, dt):
        return _datetime.timedelta(seconds=self._s)

    def tzname(self, dt):
        return str(self)

    def dst(self, dt):
        return None

    def fromutc(self, dt):
        return dt.replace(tzinfo=self) + _datetime.timedelta(seconds=self._s)

    def __eq__(self, o):
        return o.utcoffset(None) == self.utcoffset(None) if isinstance(o, (TzInfo, _datetime.timezone)) else NotImplemented

    def __hash__(self):
        return hash(self._s)

    def __str__(self):
        a = abs(self._s)
        return "UTC" if a == 0 else f"{'-' if self._s < 0 else '+'}{a // 3600:02}:{a // 60 % 60:02}" + (f":{a % 60:02}" if a % 60 else "")

    def __repr__(self):
        return f"TzInfo({self._s})"

    def __reduce__(self):
        return TzInfo, (self._s,)


TzInfo.__module__ = "pydantic_core._pydantic_core"
_TIME = r"(\d\d):(\d\d)(?::(\d\d)(?:[.,](\d+))?)?(?:([Zz])|([+\-\u2212])(\d\d):?(\d\d))?"
_patterns = {}


def _match(name, text, v):
    m = _patterns.get(name)
    if m is None:
        import re
        m = _patterns[name] = re.compile(text, re.ASCII).fullmatch
    return m(v)


def _clock(g):
    """Arguments of a time from the groups of `_TIME`."""
    h, m, s, f, z, sign, oh, om = g
    tz = TzInfo(0) if z else None
    if sign:
        off = int(oh) * 3600 + int(om) * 60
        if off >= 86400 or int(om) > 59:
            raise ValueError
        tz = TzInfo(off if sign == "+" else -off)
    return int(h), int(m), int(s or 0), int((f or "0")[:6].ljust(6, "0")), tz


class _YearZero(Exception):
    """The date is in the year 0, which `datetime` does not have."""


def _stamp(v):
    """The date of a number of seconds since 1970, or of milliseconds when they are more than 2e10."""
    if v != v or not -62167219200000 <= v < 253402300800000:
        raise ValueError
    from math import floor
    n = floor(v)
    k = 1000000 if abs(v) <= 2 * 10**10 else 1000
    n = n * k + _round((v - n) * k)
    if n < -62135596800000000:
        if n < -62167219200000000:
            raise ValueError
        raise _YearZero(n % 86400000000 != 0)
    return _datetime.datetime(1970, 1, 1, tzinfo=TzInfo(0)) + _datetime.timedelta(microseconds=n)


def _number_text(t):
    return _match("number", r"[+-]?(?:\d+(\.\d*(?:[eE][+-]?\d+)?)?|(\.\d+(?:[eE][+-]?\d+)?))", t)


def _read_datetime(t):
    m = _match("datetime", r"(\d{4})-(\d\d)-(\d\d)[Tt _]" + _TIME, t)
    if m:
        g = m.groups()
        h, mi, s, us, tz = _clock(g[3:])
        if g[0] == "0000":
            _datetime.datetime(4, int(g[1]), int(g[2]), h, mi, s)
            raise _YearZero(h or mi or s or us)
        return _datetime.datetime(int(g[0]), int(g[1]), int(g[2]), h, mi, s, us, tz)
    m = _number_text(t)
    if m:
        return _stamp(float(t) if m[1] or m[2] else int(t))
    raise ValueError


def _read_date(t):
    m = _match("date", r"(\d{4})-(\d\d)-(\d\d)", t)
    if m:
        y, mo, d = map(int, m.groups())
        if not y:
            _datetime.date(4, mo, d)
            raise _YearZero(False)
        return _datetime.date(y, mo, d)
    m = _number_text(t)
    if m and not (m[1] or m[2]):
        d = _stamp(int(t))
        if d.time() == _datetime.time(0):
            return d.date()
    raise ValueError


def _temporal(name, cls_name, what):
    cls = getattr(_datetime, cls_name)
    code = "time_delta" if name == "timedelta" else name
    delta, date, moment = name == "timedelta", name == "date", name == "datetime"

    def build(s, cfg):
        strict = s.get("strict", cfg.get("strict"))

        def against(op, b):
            def f(v, _):
                if getattr(v, "tzinfo", None) is None and getattr(b, "tzinfo", None) is not None or getattr(b, "tzinfo", None) is None and (
                        getattr(v, "tzinfo", None) is not None):
                    raise NotImplementedError("a bound with a time zone for a time without one, or the reverse")
                return op(v, b)
            return f
        checks = [(against(op, b), _rust(b), *more) for op, b, *more in _num_checks(s)]

        def f(v, st):
            if isinstance(v, cls) and not (date and isinstance(v, _datetime.datetime)):
                return _check(v, checks, v)
            js = st.mode == "json"
            only = st.strict if st.strict is not None else strict
            if not only or js:
                st.exact = min(st.exact, js and isinstance(v, str))
            unfit = bad(f"{code}_type", f"Input should be a valid {'duration' if js and delta else what}", v)
            wrong = f"{code}_parsing"
            if only and not (js and isinstance(v, str)):
                raise unfit
            if isinstance(v, bytes):
                try:
                    v = v.decode()
                except UnicodeDecodeError:
                    wrong = {"date": "date_from_datetime_parsing", "datetime": "datetime_from_date_parsing"}.get(name, wrong)
                    raise bad(wrong, f"Input should be a valid {what}, invalid text", v) from None
            if js and isinstance(v, int) and not -2**63 <= v < 2**63 and name != "time":
                raise unfit
            number = _is_number(v) and (delta and not js or not isinstance(v, bool)) and not isinstance(v, str)
            try:
                if delta:
                    if isinstance(v, str):
                        r = _parse_delta(v)
                    elif number:
                        v = v if isinstance(v, (int, float)) else float(v)
                        if v != v or abs(v) == float("inf"):
                            raise ValueError
                        r = _delta(v < 0, 0, int(abs(v)), _round((abs(v) - int(abs(v))) * 1000000) if isinstance(v, float) else 0)
                    else:
                        raise unfit
                elif name == "time":
                    if isinstance(v, str):
                        m = _match("time", _TIME, v)
                        if not m:
                            raise ValueError
                        r = cls(*_clock(m.groups()))
                    elif number:
                        v = v if isinstance(v, (int, float)) else float(v)
                        if not 0 <= v < 86400:
                            raise ValueError
                        n = int(v) * 10**6 + _round((v - int(v)) * 10**6)
                        r = cls(n // 3600000000, n // 60000000 % 60, n // 1000000 % 60, n % 1000000, TzInfo(0))
                    else:
                        raise unfit
                elif moment:
                    if isinstance(v, str):
                        try:
                            r = _read_datetime(v)
                        except ValueError:
                            if only:
                                raise
                            wrong = "datetime_from_date_parsing"
                            st.exact = 0
                            d = _read_date(v)
                            r = cls(d.year, d.month, d.day)
                    elif number:
                        r = _stamp(v if isinstance(v, (int, float)) else float(v))
                    elif isinstance(v, _datetime.date):
                        r = cls(v.year, v.month, v.day)
                    else:
                        raise unfit
                else:
                    if isinstance(v, str):
                        try:
                            r = _read_date(v)
                        except ValueError:
                            if only:
                                raise
                            wrong = "date_from_datetime_parsing"
                            st.exact = 0
                            r = _read_datetime(v)
                    elif number:
                        wrong = "date_from_datetime_parsing"
                        r = _stamp(v if isinstance(v, (int, float)) else float(v))
                    elif isinstance(v, _datetime.datetime):
                        r = v
                    else:
                        raise unfit
                    if isinstance(r, _datetime.datetime):
                        if r.time() != _datetime.time(0):
                            raise bad("date_from_datetime_inexact", "Datetimes provided to dates should have zero time - e.g. be exact dates", v)
                        r = r.date()
            except ValueError:
                raise bad(wrong, f"Input should be a valid {what}, invalid format", v) from None
            except _YearZero as e:
                if date and e.args[0] and not only:
                    raise bad("date_from_datetime_inexact", "Datetimes provided to dates should have zero time - e.g. be exact dates", v) from None
                raise bad(f"{code}_parsing", f"Input should be a valid {what}, year 0 is out of range", v) from None
            return _check(r, checks, v)
        return f
    return build


def _parse_delta(s):
    """A duration as ISO 8601 writes it, `[H]HH:MM[:SS[.f]]` or `N days, HH:MM:SS`."""
    whole, sign, s = s, s[:1] == "-", s[1:] if s[:1] in ("+", "-") else s
    days = seconds = micro = 0
    if s[:1] == "P":
        parts = _match("iso", r"P((?:\d+(?:[.,]\d*)?[YMWD])*)(?:T((?:\d+(?:[.,]\d*)?[HMS])*))?", s)
        if not parts or len(s) < 3 or not (parts[1] or parts[2]) and s != "PT":
            raise ValueError
        import re
        last = False
        for timed, text in ((False, parts[1]), (True, parts[2] or "")):
            for n, dot, f, unit in re.findall(r"(\d+)(?:([.,])(\d*))?([A-Z])", text):
                if last:
                    raise ValueError  # only the last number may have a fraction
                last = bool(dot)
                part = int(f or 0) / 10**len(f)
                if timed:
                    k = {"H": 3600, "M": 60, "S": 1}[unit]
                    seconds += int(n) * k
                    part *= k
                else:
                    k = {"Y": 365, "M": 30, "W": 7, "D": 1}[unit]
                    days += int(n) * k
                    part *= k
                    days += int(part)
                    part = (part - int(part)) * 86400
                seconds += int(part)
                micro += _round((part - int(part)) * 1000000)
        if max(days, seconds) >= 2**32:
            raise ValueError
    else:
        clock = r"(\d+):([0-5]\d)(?::([0-5]\d)(?:[.,](\d+))?)?"
        if "d" in s or "D" in s or len(whole) < 5:
            m = _match("days", r"(\d+) ?[dD](?:ays?|AYS?)?,? ?(?:" + clock + ")?", s)
            if not m or int(m[2] or 0) > 23:
                raise ValueError
            days, m = int(m[1]), m.groups()[1:]
            if days >= 2**32:
                raise ValueError
        else:
            m = _match("clock", clock, s)
            if not m:
                raise ValueError
            m = m.groups()
        h, mi, sec, f = m
        if h and len(h) == 1 and not sec:
            raise ValueError
        seconds = int(h or 0) * 3600 + int(mi or 0) * 60 + int(sec or 0)
        micro = int((f or "")[:6].ljust(6, "0"))
    return _delta(sign, days, seconds, micro)


def _delta(negative, days, seconds, micro):
    if days + (seconds + micro // 1000000) // 86400 > 999999999:
        raise ValueError
    d = _datetime.timedelta(days=days, seconds=seconds, microseconds=micro)
    return -d if negative else d


def _round(x):
    """The nearest integer, a half away from zero."""
    from math import floor
    n = floor(abs(x))
    n += abs(x) - n >= 0.5
    return n if x >= 0 else -n


def _v_decimal(s, cfg):
    from decimal import Decimal, InvalidOperation
    checks = _num_checks({k: Decimal(str(s[k])) for k in ("gt", "ge", "lt", "le", "multiple_of") if k in s})
    strict = s.get("strict", cfg.get("strict"))
    inf = s.get("allow_inf_nan", cfg.get("allow_inf_nan", False))
    digits, places = s.get("max_digits"), s.get("decimal_places")

    def f(v, st):
        if isinstance(v, Decimal):
            r = v
        elif st.mode != "json" and (st.strict if st.strict is not None else strict):
            raise bad("is_instance_of", "Input should be an instance of Decimal", v, **{"class": "Decimal"})
        elif isinstance(v, (int, float, str)) and not isinstance(v, bool):
            st.exact = min(st.exact, st.mode == "json")
            try:
                t = str(v) if isinstance(v, float) else v
                r = Decimal(t[:-2] if st.mode == "json" and isinstance(v, float) and t.endswith(".0") else t)
                if st.mode == "json" and isinstance(v, float) and "+" in t:
                    r = Decimal(int(r))
            except InvalidOperation:
                raise bad("decimal_parsing", "Input should be a valid decimal", v) from None
        else:
            raise bad("decimal_type", "Decimal input should be an integer, float, string or Decimal object", v)
        if not r.is_finite():
            if not inf:
                raise bad("finite_number", "Input should be a finite number", v)
            return r
        if digits is not None or places is not None:
            _, ds, e = r.normalize().as_tuple()
            n, d = (len(ds) + e, 0) if e >= 0 else (max(len(ds), -e), -e)
            if digits is not None and n > digits:
                raise bad("decimal_max_digits", f"Decimal input should have no more than {_plural(digits, 'digit')} in total", v, max_digits=digits)
            if places is not None and d > places:
                raise bad("decimal_max_places", f"Decimal input should have no more than {_plural(places, 'decimal place')}", v, decimal_places=places)
            if digits is not None and places is not None and n - d > digits - places:
                raise bad("decimal_whole_digits", f"Decimal input should have no more than {_plural(digits - places, 'digit')} before the decimal point", v,
                          whole_digits=digits - places)
        return _check(r, checks, v)
    return f


def _v_uuid(s, cfg):
    from uuid import UUID
    strict = s.get("strict", cfg.get("strict"))

    def f(v, st):
        if isinstance(v, UUID):
            return v
        if st.mode != "json" and (st.strict if st.strict is not None else strict):
            raise bad("is_instance_of", "Input should be an instance of UUID", v, **{"class": "UUID"})
        if st.mode != "json":
            st.exact = 0
        t = v
        if isinstance(v, bytes):
            if len(v) == 16:
                return UUID(bytes=v)
            t = v.decode("latin-1")
        if not isinstance(t, str):
            raise bad("uuid_type", "UUID input should be a string, bytes or UUID object", v)
        if not _match("uuid", r"(?:urn:uuid:)?[0-9A-Fa-f]{8}(-?)[0-9A-Fa-f]{4}\1[0-9A-Fa-f]{4}\1[0-9A-Fa-f]{4}\1[0-9A-Fa-f]{12}", t[1:-1] if t[:1] == "{" and t[-1:] == "}" else t):
            raise bad("uuid_parsing", "Input should be a valid UUID, invalid format", v)
        return UUID(t)
    return f


def _members(fs, v, st, name, extra=None):
    """The fields `(name, validator, default)` of a structure, from the dict `v`; a default is what takes no argument, None for a field that must be there."""
    out, errs = {}, []
    done = 0
    for n, g, default in fs:
        if n in v:
            done += 1
            try:
                out[n] = g(v[n], st)
            except Invalid as e:
                errs += at(n, e.errs)
        elif default is None:
            errs.append({"type": "missing", "loc": (n,), "msg": "Field required", "input": v})
        else:
            default(out, n)
    if extra is not None:
        for k in v:
            if not isinstance(k, str):
                errs.append({"type": "invalid_key", "loc": (str(k),), "msg": "Keys should be strings", "input": k})
            elif extra == "forbid" and not any(n == k for n, _, _ in fs):
                errs.append({"type": "extra_forbidden", "loc": (k,), "msg": "Extra inputs are not permitted", "input": v[k]})
    if errs:
        raise Invalid(errs)
    st.count = (st.count or 0) + done
    return out


def _v_typed_dict(s, cfg):
    cfg = s.get("cfg", cfg)
    fs = [(n, compile(x, cfg), None if req else lambda out, n: None) for n, x, req in s["members"]]
    strict = cfg.get("strict")
    if cfg.get("extra") == "allow":
        raise NotImplementedError("a TypedDict with extra='allow'")

    def f(v, st):
        if not isinstance(v, dict) and (st.strict if st.strict is not None else strict) or not isinstance(v, _Mapping):
            raise bad("dict_type", "Input should be an object" if st.mode == "json" else "Input should be a valid dictionary", v)
        return _members(fs, v, st, None, "forbid" if cfg.get("extra") == "forbid" else None)
    return f


def _v_dataclass(s, cfg):
    cls = s["cls"]
    cfg = s.get("cfg", cfg)
    fs = [(m[0], compile(m[1], cfg), None if m[2] else lambda out, n: None) for m in s["members"] if len(m) < 4]
    strict = cfg.get("strict")
    if cfg.get("extra") == "allow":
        raise NotImplementedError("a dataclass with extra='allow'")

    def f(v, st):
        if isinstance(v, cls):
            return v
        if st.mode != "json" and (st.strict if st.strict is not None else strict):
            raise bad("dataclass_exact_type", f"Input should be an instance of {cls.__name__}", v, class_name=cls.__name__)
        if not isinstance(v, dict):
            raise bad("dataclass_type", "Input should be an object" if st.mode == "json" else f"Input should be a dictionary or an instance of {cls.__name__}", v,
                      class_name=cls.__name__)
        st.exact = min(st.exact, 1)
        d = _members(fs, v, st, None, cfg.get("extra") or "text")
        make = getattr(cls, "__pydantic_make__", None)
        return make(d, st) if make else user(lambda: cls(**d), (), v)
    return f


def _v_named_tuple(s, cfg):
    cls = s["cls"]
    ds = cls._field_defaults
    fs = [(n, compile(x, cfg), (lambda out, n: out.__setitem__(n, ds[n])) if n in ds else None) for n, x in s["members"]]
    strict = cfg.get("strict")

    def f(v, st):
        if isinstance(v, dict):
            return cls(**_members(fs, v, st, None, "forbid"))
        if not isinstance(v, (tuple, list)) and (st.mode == "json" or isinstance(v, (str, bytes, bytearray)) or not hasattr(v, "__iter__") or isinstance(v, type)):
            raise bad("named_tuple_type", "Input should be an array or an object" if st.mode == "json" else
                      f"Input should be a tuple, list, dictionary or an instance of {cls.__name__}", v, class_name=cls.__name__)
        v = list(v)
        out, errs = [], []
        if len(v) > len(fs):
            raise bad("too_long", f"NamedTuple should have at most {_plural(len(fs), 'item')} after validation, not {len(v)}", v, field_type="NamedTuple",
                      max_length=len(fs), actual_length=len(v))
        for i, (n, g, d) in enumerate(fs):
            if i < len(v):
                try:
                    out.append(g(v[i], st))
                except Invalid as e:
                    errs += at(i, e.errs)
            elif d is None:
                errs.append({"type": "missing", "loc": (i,), "msg": "Field required", "input": v})
            else:
                out.append(ds[n])
        if errs:
            raise Invalid(errs)
        return cls(*out)
    return f


def _v_any(s, cfg):
    def f(v, st):
        st.exact = min(st.exact, 1)
        return v
    return f


def _v_none(s, cfg):
    def f(v, st):
        if v is None:
            return None
        raise bad("none_required", "Input should be null" if st.mode == "json" else "Input should be None", v)
    return f


def _v_callable(s, cfg):
    def f(v, st):
        if callable(v):
            st.exact = min(st.exact, 1)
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
    "any": _v_any, "none": _v_none, "int": _v_int, "float": _v_float, "bool": _v_bool, "str": _v_str, "bytes": _v_bytes,
    "literal": _v_literal, "enum": _v_enum, "list": _seq("list", lambda x: x, list),
    "set": _seq("set", set, set), "frozenset": _seq("frozenset", frozenset, frozenset), "deque": _v_deque, "ordered-dict": _v_odict, "type": _v_type, "own": _v_own, "later": _v_later, "json": _v_json,
    "uuid": _v_uuid, "typed-dict": _v_typed_dict, "dataclass": _v_dataclass, "named-tuple": _v_named_tuple,
    "tuple": _v_tuple, "dict": _v_dict, "nullable": _v_nullable, "union": _v_union, "tagged-union": _v_tagged, "is-instance": _v_instance,
    "is-subclass": _v_subclass, "chain": _v_chain, "function-plain": _v_function, "function-before": _v_function, "function-after": _v_function,
    "function-wrap": _v_function, "default": _v_default, "model": _v_model, "sequence": _v_seqany, "callable": _v_callable, "decimal": _v_decimal,
    "date": _temporal("date", "date", "date"), "time": _temporal("time", "time", "time"), "datetime": _temporal("datetime", "datetime", "datetime"),
    "timedelta": _temporal("timedelta", "timedelta", "timedelta"), "custom-error": _v_custom_error,
    "lax-or-strict": _v_mode("strict_schema", "lax_schema", lambda st, c: st.strict if st.strict is not None else c.get("strict")),
    "json-or-python": _v_mode("json_schema", "python_schema", lambda st, c: st.mode == "json"),
}


_OTHERS = ("url multi-host-url generator complex missing-sentinel model-fields dataclass-args dataclass-field typed-dict-field model-field computed-field "
           "arguments arguments-v3 call definitions definition-ref invalid").split()


def compile(schema, cfg=None):
    """Validator function `(value, state) -> value` for a core schema; raises Invalid."""
    b = _BUILD.get(schema["type"])
    if b is None:
        if schema["type"] in _OTHERS:
            raise NotImplementedError(f"core schemas of type {schema['type']!r}")
        raise SchemaError(f"unknown core schema type {schema['type']!r}")
    if "min_length" in schema or "max_length" in schema:
        _len_checked(schema)
    return b(schema, cfg or {})


class SchemaError(Exception):
    pass


# ---------------------------------------------------------------- serialisers
class SerState:
    def __init__(self, mode="python", by_alias=False, exclude_unset=False, exclude_defaults=False, exclude_none=False, round_trip=False, context=None,
                 fallback=None, as_any=False):
        self.mode, self.by_alias, self.exclude_unset, self.exclude_defaults, self.as_any = mode, by_alias, exclude_unset, exclude_defaults, as_any
        self.inf = self.text = False  # inf: infinite numbers and NaN stay in JSON; text: the result is written as JSON text
        self.small, self.field_name = False, None  # small: a float was met that Python and Rust write in two ways
        self.exclude_none, self.round_trip, self.context, self.fallback = exclude_none, round_trip, context, fallback
        self.include = self.exclude = None

    def mode_is_json(self):
        return self.mode == "json"


def used(when, v, st):
    return when == "always" or (when == "unless-none" and v is not None) or (when.startswith("json") and st.mode == "json" and (when == "json" or v is not None))


def serialized(fn, args):
    """What a user's serializer gives."""
    try:
        return fn(*args)
    except (PydanticSerializationError, PydanticOmit, NotImplementedError, RecursionError):
        raise
    except Exception as e:
        raise PydanticSerializationError(f"Error calling function `{getattr(fn, '__name__', fn)}`: {type(e).__name__}: {e}") from e


def _spec(spec, n):
    """The include/exclude specification of a list or tuple of length `n`: as in Rust, an index is taken modulo the length."""
    if spec is None or not n or not any(isinstance(k, (int, float)) and not 0 <= k < n for k in spec):
        return spec
    return {k % n if isinstance(k, (int, float)) else k: x for k, x in spec.items()} if isinstance(spec, dict) else {
        k % n if isinstance(k, (int, float)) else k for k in spec}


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
    return _infer(v, st, inc, exc)


def _infer(v, st, inc=None, exc=None):
    """The same for a value whose class says nothing."""
    if v is None:
        return v
    cls = type(v)
    js = st.mode == "json"
    if isinstance(v, _enum.Enum):
        return infer(v.value, st) if js else v
    if isinstance(v, (int, str)):
        return v if not js else int(v) if isinstance(v, int) else str(v)
    if isinstance(v, float):
        if js:
            if v != v or v in (float("inf"), float("-inf")):
                return v if st.inf else None
            if -1e-4 < v < 1e-4:
                st.small = True
        return v
    if isinstance(v, dict):
        return {(_key(k, st) if js else infer(k, st)): infer(x, st, narrow(inc, k), narrow(exc, k)) for k, x in v.items()
                if not excluded(exc, k) and (inc is None or k in inc or "__all__" in inc)}
    if isinstance(v, (list, tuple)):
        inc, exc = _spec(inc, len(v)), _spec(exc, len(v))
        out = [infer(x, st, narrow(inc, i), narrow(exc, i)) for i, x in enumerate(v) if not excluded(exc, i) and (inc is None or i in inc or "__all__" in inc)]
        return out if js or cls is list else tuple(out)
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
            if not st.text:
                raise
            raise PydanticSerializationError(f"Error serializing to JSON: invalid utf-8 sequence of 1 bytes from index {e.start}") from None
    if hasattr(v, "isoformat"):
        s = v.isoformat()
        return s[:-6] + "Z" if s.endswith("+00:00") else s
    if cls.__name__ == "timedelta":
        return _delta_iso(v)
    if cls.__name__ in ("Decimal", "UUID") or hasattr(v, "__fspath__") or cls.__module__ == "ipaddress":
        return str(v)
    if hasattr(v, "__iter__") and hasattr(v, "__next__") or cls.__name__ == "deque":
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
    y, days = divmod(d.days, 365)
    out = "P" + (f"{y}Y" if y else "") + (f"{days}D" if days else "")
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
    """Function `(value, state, include, exclude) -> data` for schemas that do more than `infer` with the value, else None."""
    ser = s.get("serialization")
    if ser is not None and "function" in ser:
        fn, when, info = ser["function"], ser.get("when_used", "always"), ser.get("info")
        inner = serializer({k: v for k, v in s.items() if k != "serialization"}) or _infer

        def f(v, st, inc=None, exc=None):
            if not used(when, v, st):
                return inner(v, st, inc, exc)
            args = (v,) if ser["type"] == "function-plain" else (v, lambda x, i=None: inner(x, st, inc, exc))
            return infer(serialized(fn, (*args, st) if info else args), st)
        return f
    t = s["type"]
    if t == "float":
        def f(v, st, inc=None, exc=None):
            return float(v) if st.text and type(v) is int else infer(v, st, inc, exc)
        return f
    if t == "model":
        cls = s["cls"]

        def f(v, st, inc=None, exc=None):
            if type(v) is cls or st.as_any or not isinstance(v, cls):
                return infer(v, st, inc, exc)
            return cls.__pydantic_serialize__(v, st, cls, inc, exc)
        return f
    if t == "later":
        g = None

        def f(v, st, inc=None, exc=None):
            nonlocal g
            if g is None:
                g = serializer(s["of"])
            return g(v, st, inc, exc)
        return f
    if t in ("dataclass", "typed-dict", "named-tuple"):
        cls = s["cls"]
        fs = {n: serializer(x) or infer for n, x, *_ in s["members"]}
        if t == "dataclass":
            def f(v, st, inc=None, exc=None):
                if not isinstance(v, cls) or st.as_any and type(v) is not cls:
                    return infer(v, st, inc, exc)
                return {n: g(getattr(v, n), st, narrow(inc, n), narrow(exc, n)) for n, g in fs.items() if not excluded(exc, n) and (inc is None or n in inc)}
        elif t == "typed-dict":
            def f(v, st, inc=None, exc=None):
                if not isinstance(v, dict):
                    return infer(v, st, inc, exc)
                return {n: fs.get(n, infer)(x, st, narrow(inc, n), narrow(exc, n)) for n, x in v.items() if not excluded(exc, n) and (inc is None or n in inc)}
        else:
            def f(v, st, inc=None, exc=None):
                if not isinstance(v, tuple) or len(v) != len(fs):
                    return infer(v, st, inc, exc)
                r = [g(x, st) for g, x in zip(fs.values(), v)]
                return r if st.mode == "json" else tuple(r)
        return f
    if t in ("nullable", "default", "function-before", "function-after", "function-wrap", "custom-error"):
        g = serializer(s["schema"])
        return g and (lambda v, st, inc=None, exc=None: None if v is None else g(v, st, inc, exc))
    if t in ("list", "set", "frozenset", "sequence", "deque") and ("items_schema" in s or t == "deque"):
        g = serializer(s["items_schema"]) if "items_schema" in s else None
        if g is None and t not in ("deque", "sequence"):
            return None
        g = g or infer
        whole = t == "sequence"  # `Sequence[T]`, for which indices are compared as they are

        def f(v, st, inc=None, exc=None):
            if isinstance(v, (str, bytes)) or not hasattr(v, "__iter__"):
                return infer(v, st, inc, exc)
            if inc is not None or exc is not None:
                v = v if hasattr(v, "__len__") else list(v)
                if whole:
                    if any(isinstance(k, (int, float)) and k < 0 for q in (inc, exc) if q is not None for k in q):
                        raise NotImplementedError("a negative index in include or exclude for a Sequence")
                else:
                    inc, exc = _spec(inc, len(v)), _spec(exc, len(v))
            elif whole and g is infer:
                return infer(v, st)
            r = [g(x, st, narrow(inc, i), narrow(exc, i)) for i, x in enumerate(v) if not excluded(exc, i) and (inc is None or i in inc or "__all__" in inc)]
            return r if st.mode == "json" or type(v) is list else type(v)(r)
        return f
    if t == "tuple" and s["items_schema"]:
        gs = [serializer(x) for x in s["items_schema"]]
        if not any(gs):
            return None
        var = s.get("variadic_item_index")
        if var is not None and len(gs) != 1:
            raise NotImplementedError("serializers in a tuple with items before or after a part of any length")
        gs = [g or infer for g in gs]

        def f(v, st, inc=None, exc=None):
            if not isinstance(v, (tuple, list)):
                return infer(v, st, inc, exc)
            inc, exc = _spec(inc, len(v)), _spec(exc, len(v))
            r = [(gs[0] if var is not None else gs[i] if i < len(gs) else infer)(x, st, narrow(inc, i), narrow(exc, i)) for i, x in enumerate(v)
                 if not excluded(exc, i) and (inc is None or i in inc or "__all__" in inc)]
            return r if st.mode == "json" else tuple(r)
        return f
    if t in ("dict", "ordered-dict"):
        a = serializer(s["keys_schema"]) if "keys_schema" in s else None
        b = serializer(s["values_schema"]) if "values_schema" in s else None
        if a or b:
            b = b or infer

            def f(v, st, inc=None, exc=None):
                if not isinstance(v, dict):
                    return infer(v, st, inc, exc)
                return {(_key(a(k, st) if a else k, st) if st.mode == "json" else a(k, st) if a else infer(k, st)): b(x, st, narrow(inc, k), narrow(exc, k)) for k, x in v.items()
                        if not excluded(exc, k) and (inc is None or k in inc or "__all__" in inc)}
            return f
        return None
    if t in ("union", "tagged-union"):
        ch = s["choices"]
        ch = [c[0] if isinstance(c, tuple) else c for c in (ch.values() if isinstance(ch, dict) else ch)]
        gs = [serializer(c) if c["type"] != "float" and (c["type"] not in ("deque", "sequence") or "items_schema" in c and serializer(c["items_schema"])) else None for c in ch]
        kinds = {c["type"] for c in ch}
        if "float" in kinds and "int" not in kinds:
            def f(v, st, inc=None, exc=None, g=serializer({"type": "union", "choices": [c for c in ch if c["type"] != "float"]}) or infer):
                if type(v) is int and st.text:
                    raise NotImplementedError("an integer in a union with float, as JSON text")
                return g(v, st, inc, exc)
            return f
        if not any(gs):
            return None
        if any(g is not None and c["type"] not in ("model", "dataclass", "is-instance", "list", "set", "frozenset", "tuple", "dict") for c, g in zip(ch, gs)):
            def f(v, st, inc=None, exc=None):
                raise NotImplementedError("the serialization of a union where one of the types has its own")
            return f
        by_type = {"list": list, "set": set, "frozenset": frozenset, "tuple": tuple, "dict": dict}
        ways = [(c["cls"] if "cls" in c else by_type[c["type"]], g) for c, g in zip(ch, gs) if g is not None]
        kinds = [by_type.get(c["type"]) for c in ch]

        def unknown(*_):
            raise NotImplementedError("the serialization of a union of two lists, tuples, sets or dicts")
        ways = [(w, unknown if w in by_type.values() and kinds.count(w) > 1 else g) for w, g in ways]

        def f(v, st, inc=None, exc=None):
            for exact in (True, False):
                for c, g in ways:
                    if type(v) is c if exact else isinstance(v, c):
                        return g(v, st, inc, exc)
            return infer(v, st, inc, exc)
        return f
    if t == "chain":
        return serializer(s["steps"][-1])
    if t == "json":
        g = serializer(s["schema"]) or infer

        def f(v, st, inc=None, exc=None):
            if st.round_trip:
                raise NotImplementedError("Json with round_trip")
            return g(v, st, inc, exc)
        return f
    return None


def dumps(v, st, indent=None, ensure_ascii=False):
    """The text of JSON data; Rust writes 1e-7 where Python has 1e-07."""
    if not st.small:
        return _json.dumps(v, indent=indent, separators=None if indent is not None else (",", ":"), ensure_ascii=ensure_ascii)
    if indent is not None:
        raise NotImplementedError("numbers below 0.0001 in JSON with an indentation")
    text = lambda x: _json.dumps(x, ensure_ascii=ensure_ascii)

    def go(x):
        if isinstance(x, float):
            t = float.__repr__(x)
            if 1e-5 <= abs(x) < 1e-4:
                m, _, e = t.lstrip("-").partition("e")
                return "-" * (x < 0) + "0." + "0" * (int(e[1:]) - 1) + m.replace(".", "")
            return t.replace("e-0", "e-")
        if isinstance(x, dict):
            return "{" + ",".join([text(k) + ":" + go(y) for k, y in x.items()]) + "}"
        return "[" + ",".join(map(go, x)) + "]" if isinstance(x, list) else text(x)
    return go(v)


def _refuse(what, kw, *harmless):
    """Options without effect here are not ignored in silence, unless they have their usual value."""
    for k, v in kw.items():
        if k not in harmless and v not in (None, False) and not (k == "warnings" and v is True):
            raise NotImplementedError(f"{what} with {k}={v!r}")


def _jsonable(v, kw):
    known = {k: kw.pop(k) for k in ("by_alias", "exclude_none", "context", "fallback") if k in kw}
    _refuse("to_jsonable_python", {k: x for k, x in kw.items() if (k, x) not in (("timedelta_mode", "iso8601"), ("bytes_mode", "utf8"), ("inf_nan_mode", "constants"))})
    st = SerState("json", **{"by_alias": True, **known})
    st.inf = True
    return infer(v, st), st


def to_jsonable_python(v, **kw):
    return _jsonable(v, kw)[0]


def to_json(v, *, indent=None, **kw):
    r, st = _jsonable(v, kw)
    return dumps(r, st, indent).encode()


def _object(pairs):
    d = dict(pairs)
    if len(d) != len(pairs):
        raise NotImplementedError("an object of JSON that gives a key twice")
    return d


def parse_json(data):
    """The value of a JSON text; Invalid when it is not one. The words of the message are Python's."""
    try:
        return _json.loads(data, object_pairs_hook=_object)
    except ValueError as e:
        raise bad("json_invalid", f"Invalid JSON: {e}", data, error=str(e)) from None


def from_json(data, **kw):
    _refuse("from_json", {k: v for k, v in kw.items() if (k, v) not in (("allow_inf_nan", True), ("cache_strings", True), ("cache_strings", "all"))})
    return _json.loads(data)


class SchemaValidator:
    def __init__(self, schema, config=None):
        self._f = compile(schema, config or {})
        self.title = (config or {}).get("title") or label(schema)

    def validate_python(self, v, *, strict=None, context=None, **kw):
        _refuse("validate_python", kw)
        try:
            return self._f(v, State(strict, "python", context))
        except Invalid as e:
            raise ValidationError(self.title, e.errs) from None

    def validate_json(self, v, *, strict=None, context=None, **kw):
        _refuse("validate_json", kw)
        try:
            return self._f(parse_json(v), State(strict, "json", context))
        except Invalid as e:
            raise ValidationError(self.title, e.errs) from None


    def get_default_value(self, *a, **kw):
        raise NotImplementedError("SchemaValidator.get_default_value")

    def validate_strings(self, *a, **kw):
        raise NotImplementedError("SchemaValidator.validate_strings")

    def validate_assignment(self, *a, **kw):
        raise NotImplementedError("SchemaValidator.validate_assignment")

    def isinstance_python(self, v, **kw):
        try:
            self.validate_python(v, **kw)
        except ValidationError:
            return False
        return True


class SchemaSerializer:
    def __init__(self, schema, config=None):
        self._f = serializer(schema) or infer

    def to_python(self, v, *, mode="python", **kw):
        _refuse("to_python", kw)
        return self._f(v, SerState(mode))

    def to_json(self, v, *, indent=None, **kw):
        _refuse("to_json", kw)
        st = SerState("json")
        st.text = True
        return dumps(self._f(v, st), st, indent).encode()


def __getattr__(name):
    if name in ("Url", "MultiHostUrl", "PydanticSerializationUnexpectedValue", "Some", "ArgsKwargs"):
        raise NotImplementedError(f"pydantic_core.{name}")
    raise AttributeError(f"module 'pydantic_core' has no attribute {name!r}")
