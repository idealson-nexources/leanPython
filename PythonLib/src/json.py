"""JSON encoder and decoder."""
import _json


class JSONDecodeError(ValueError):
    def __init__(self, msg, doc, pos):
        lineno = doc.count("\n", 0, pos) + 1
        colno = pos - doc.rfind("\n", 0, pos)
        super().__init__(f"{msg}: line {lineno} column {colno} (char {pos})")
        self.msg, self.doc, self.pos, self.lineno, self.colno = msg, doc, pos, lineno, colno


_FLOAT = float.__repr__


def _float(o, allow_nan):
    if o != o:
        t = "NaN"
    elif o == float("inf"):
        t = "Infinity"
    elif o == float("-inf"):
        t = "-Infinity"
    else:
        return _FLOAT(o)
    if not allow_nan:
        raise ValueError("Out of range float values are not JSON compliant: " + repr(o))
    return t


class JSONEncoder:
    item_separator = ", "
    key_separator = ": "

    def __init__(self, *, skipkeys=False, ensure_ascii=True, check_circular=True, allow_nan=True, sort_keys=False, indent=None, separators=None,
                 default=None):
        self.skipkeys, self.ensure_ascii, self.check_circular = skipkeys, ensure_ascii, check_circular
        self.allow_nan, self.sort_keys, self.indent = allow_nan, sort_keys, indent
        if separators is not None:
            self.item_separator, self.key_separator = separators
        elif indent is not None:
            self.item_separator = ","
        if default is not None:
            self.default = default

    def default(self, o):
        raise TypeError(f"Object of type {o.__class__.__name__} is not JSON serializable")

    def iterencode(self, o, _one_shot=False):
        yield self.encode(o)

    def encode(self, o):
        out = []
        ind = self.indent
        if ind is not None and not isinstance(ind, str):
            ind = " " * ind
        self._enc(o, out, ind, "\n", set())
        return "".join(out)

    def _key(self, k):
        if isinstance(k, str):
            return k
        if k is True:
            return "true"
        if k is False:
            return "false"
        if k is None:
            return "null"
        if isinstance(k, float):
            return _float(k, self.allow_nan)
        if isinstance(k, int):
            return int.__repr__(k)
        if self.skipkeys:
            return None
        raise TypeError(f"keys must be str, int, float, bool or None, not {k.__class__.__name__}")

    def _enc(self, o, out, ind, nl, active):
        if isinstance(o, str):
            out.append(_json.quote(o, self.ensure_ascii))
        elif o is None:
            out.append("null")
        elif o is True:
            out.append("true")
        elif o is False:
            out.append("false")
        elif isinstance(o, int):
            out.append(int.__repr__(o))
        elif isinstance(o, float):
            out.append(_float(o, self.allow_nan))
        else:
            if id(o) in active:
                raise ValueError("Circular reference detected")
            active.add(id(o))
            if isinstance(o, (list, tuple)):
                self._seq(o, out, ind, nl, active)
            elif isinstance(o, dict):
                self._map(o, out, ind, nl, active)
            else:
                self._enc(self.default(o), out, ind, nl, active)
            active.discard(id(o))

    def _seq(self, o, out, ind, nl, active):
        if not o:
            out.append("[]")
            return
        sep = self.item_separator
        inner = nl
        if ind is not None:
            inner = nl + ind
            sep += inner
            out.append("[" + inner)
        else:
            out.append("[")
        first = True
        for x in o:
            if first:
                first = False
            else:
                out.append(sep)
            self._enc(x, out, ind, inner, active)
        out.append(nl + "]" if ind is not None else "]")

    def _map(self, o, out, ind, nl, active):
        if not o:
            out.append("{}")
            return
        sep = self.item_separator
        inner = nl
        if ind is not None:
            inner = nl + ind
            sep += inner
            out.append("{" + inner)
        else:
            out.append("{")
        items = sorted(o.items()) if self.sort_keys else o.items()
        first = True
        for k, v in items:
            k = self._key(k)
            if k is None:
                continue
            if first:
                first = False
            else:
                out.append(sep)
            out.append(_json.quote(k, self.ensure_ascii))
            out.append(self.key_separator)
            self._enc(v, out, ind, inner, active)
        out.append(nl + "}" if ind is not None else "}")


def dumps(obj, *, skipkeys=False, ensure_ascii=True, check_circular=True, allow_nan=True, cls=None, indent=None, separators=None, default=None,
          sort_keys=False, **kw):
    return (cls or JSONEncoder)(skipkeys=skipkeys, ensure_ascii=ensure_ascii, check_circular=check_circular, allow_nan=allow_nan, indent=indent,
                                separators=separators, default=default, sort_keys=sort_keys, **kw).encode(obj)


def dump(obj, fp, **kw):
    fp.write(dumps(obj, **kw))


class JSONDecoder:
    def __init__(self, *, object_hook=None, parse_float=None, parse_int=None, parse_constant=None, strict=True, object_pairs_hook=None):
        self._h = (object_hook, object_pairs_hook, parse_float, parse_int)

    def raw_decode(self, s, idx=0):
        try:
            return _json.parse(s, *self._h, idx)
        except ValueError as e:
            if type(e) is not ValueError or len(e.args) != 2:
                raise
            err = JSONDecodeError(e.args[0], s, e.args[1])
        raise err

    def decode(self, s):
        v, end = self.raw_decode(s, 0)
        while end < len(s) and s[end] in " \t\n\r":
            end += 1
        if end != len(s):
            raise JSONDecodeError("Extra data", s, end)
        return v


def loads(s, *, cls=None, **kw):
    if isinstance(s, (bytes, bytearray)):
        s = s.decode("utf-8")
    elif not isinstance(s, str):
        raise TypeError(f"the JSON object must be str, bytes or bytearray, not {s.__class__.__name__}")
    elif s.startswith("\ufeff"):
        raise JSONDecodeError("Unexpected UTF-8 BOM (decode using utf-8-sig)", s, 0)
    return (cls or JSONDecoder)(**kw).decode(s)


def load(fp, **kw):
    return loads(fp.read(), **kw)
