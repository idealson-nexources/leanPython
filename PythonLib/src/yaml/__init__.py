"""YAML 1.1 loader and dumper for configuration files. What is known to be read or written as PyYAML does is described by `_check` and `_represent`;
the rest (anchors, tags, scalars over several lines, …) raises NotImplementedError. `tests/replacements/yaml_subset.py` compares the two."""
import re as _re
import datetime as _dt

__version__ = "6.0"


class YAMLError(Exception): pass


class Mark:
    def __init__(self, line, column):
        self.line, self.column = line, column

    def __str__(self):
        return f'  in "<unicode string>", line {self.line + 1}, column {self.column + 1}'


class MarkedYAMLError(YAMLError):
    def __init__(self, context=None, context_mark=None, problem=None, problem_mark=None, note=None):
        self.context, self.problem, self.problem_mark = context, problem, problem_mark

    def __str__(self):
        return "\n".join(str(x) for x in (self.context, self.problem, self.problem_mark) if x is not None)


class ScannerError(MarkedYAMLError): pass
class ParserError(MarkedYAMLError): pass
class ConstructorError(MarkedYAMLError): pass
class RepresenterError(YAMLError): pass
class SafeLoader: pass
class SafeDumper: pass


Loader = FullLoader = CSafeLoader = SafeLoader
CSafeDumper = SafeDumper


class Dumper: pass


_INT = _re.compile(r"[-+]?0b[01_]+$|[-+]?0[0-7_]+$|[-+]?(?:0|[1-9][0-9_]*)$|[-+]?0x[0-9a-fA-F_]+$|[-+]?[1-9][0-9_]*(?::[0-5]?[0-9])+$", _re.ASCII)
_FLOAT = _re.compile(r"[-+]?[0-9][0-9_]*\.[0-9_]*(?:[eE][-+][0-9]+)?$|\.[0-9][0-9_]*(?:[eE][-+][0-9]+)?$|[-+]?[0-9][0-9_]*(?::[0-5]?[0-9])+\.[0-9_]*$", _re.ASCII)
_DATE = _re.compile(r"\d{4}-\d\d-\d\d$", _re.ASCII)
_STAMP = _re.compile(r"\d{4}-\d\d?-\d\d?(?:[Tt]|[ \t]+)\d\d?:\d\d:\d\d(?:\.\d*)?(?:[ \t]*(?:Z|[-+]\d\d?(?::\d\d)?))?$", _re.ASCII)
_ESC = {"n": "\n", "t": "\t", "r": "\r", "0": "\0", "a": "\a", "b": "\b", "e": "\x1b", "f": "\f", "v": "\v", " ": " ", '"': '"', "/": "/", "\\": "\\", "N": "\x85", "_": "\xa0"}


def _scalar(s):
    if s in ("", "~", "null", "Null", "NULL"):
        return None
    if s in ("true", "True", "TRUE", "yes", "Yes", "YES", "on", "On", "ON"):
        return True
    if s in ("false", "False", "FALSE", "no", "No", "NO", "off", "Off", "OFF"):
        return False
    if _INT.match(s):
        t = s.replace("_", "")
        sg = -1 if t[0] == "-" else 1
        t = t.lstrip("+-")
        if ":" in t:
            n = 0
            for x in t.split(":"):
                n = n * 60 + int(x)
            return sg * n
        return sg * (int(t, 0) if t[:2] in ("0x", "0b") else int(t, 8) if t[0] == "0" and len(t) > 1 else int(t))
    if _FLOAT.match(s):
        if ":" in s:
            _refuse("a floating-point number in base 60")
        return float(s.replace("_", ""))
    if s in (".inf", ".Inf", ".INF", "+.inf", "+.Inf", "+.INF", "-.inf", "-.Inf", "-.INF"):
        return float("-inf" if s[0] == "-" else "inf")
    if s in (".nan", ".NaN", ".NAN"):
        return float("nan")
    if _DATE.match(s):
        return _dt.date.fromisoformat(s)
    if _STAMP.match(s):
        if not _re.match(r"\d{4}-\d\d-\d\d[T ]\d\d:\d\d:\d\d(\.\d{1,6})?(Z|[-+]\d\d:\d\d)?$", s):
            _refuse(f"the timestamp {s!r}")
        t = _dt.datetime.fromisoformat(s)
        return t.replace(tzinfo=_dt.timezone(t.utcoffset())) if t.tzinfo is not None else t
    return s


def _refuse(what):
    raise NotImplementedError(f"yaml (the replacement of LeanPython): {what}")


_PLAIN = r"(?:[\w./+~$(^;\\]|-(?=[^\s\-]))(?:[^\s:#]|:(?=\S)|(?<=\S)#| +(?=[^\s#:]))*"
_QUOTED = r"""'(?:[^'\n]|'')*'|"(?:[^"\\\n]|\\["\\/ntr0abefv]|\\x[0-9a-fA-F]{2}|\\u[0-9a-fA-F]{4})*\""""
_ITEM = rf"(?:(?:[\w./+]|-(?=\w))(?:[^\s:#,\[\]{{}}'\"]| +(?=[^\s:#,\[\]{{}}'\"]))*|{_QUOTED})"
_FLOW = _re.compile(rf"\[ *(?:{_ITEM} *(?:, *{_ITEM} *)*)?\]|\{{ *(?:{_ITEM}: +{_ITEM} *(?:, *{_ITEM}: +{_ITEM} *)*)?\}}")
_LINE = _re.compile(rf"(?P<at> *(?:- +)*)(?:(?P<dash>-)|(?P<key>(?:{_PLAIN}|{_QUOTED}) *):(?= |$))? *(?P<value>{_PLAIN}|{_QUOTED}|[|>][-+]?|[\[{{].*[\]}}])?(?: +#.*|(?<![^ ])#.*)?$")


def _check(text):
    """Refuse a document that has more than keys, lists by `-`, scalars on one line, blocks with `|` or `>` and lists and dictionaries in brackets on one line."""
    no = lambda i: _refuse(f"line {i + 1} of the document, {lines[i][:80]!r}")
    lines = text.split("\n")
    if not text.replace("\n", "").isprintable():
        _refuse("a tab or a control character in a document")
    i, last, alone, count = 0, None, None, 0
    while i < len(lines):
        line = lines[i].rstrip()
        n = i
        i += 1
        if not line or line.lstrip().startswith("#"):
            continue
        m = _LINE.match(line)
        if not m or line.startswith("..."):
            no(n)
        value = m["value"]
        count += 1
        if m["key"] is None and m["dash"] is None and "-" not in m["at"]:
            alone = n
        if alone is not None and count > 1:
            no(n)
        here = len(line) - len(line.lstrip())
        if last is not None and here > last:
            no(n)
        col = len(m["at"]) if m["key"] is not None else len(m["at"].rstrip()) - 1
        last = col if value or m["key"] is None and m["dash"] is None else None
        if not value:
            continue
        if value[0] in "[{" and not m["value"].startswith("'"):
            while (q := _FLOW.sub("x", value)) != value:
                value = q
            if value != "x":
                no(n)
        elif value[0] in "|>":
            if alone is not None:
                no(n)
            deep = None
            while i < len(lines):
                l = lines[i]
                k = len(l) - len(l.lstrip(" "))
                if l.strip(" "):
                    if k <= col:
                        break
                    if deep is None:
                        deep = k
                    if k < deep:
                        no(i)
                elif deep is None:
                    no(i)
                i += 1
            if deep is None or i == len(lines) and lines[-1]:
                no(n)


class _Parser:
    """Recursive descent over the characters of one document."""

    def __init__(self, text):
        self.s, self.i, self.anchors = text, 0, {}

    def err(self, msg, cls=ParserError, ctx=None):
        line = self.s.count("\n", 0, self.i)
        raise cls(ctx, None, msg, Mark(line, self.i - (self.s.rfind("\n", 0, self.i) + 1)))

    def col(self):
        return self.i - (self.s.rfind("\n", 0, self.i) + 1)

    def peek(self, k=0):
        j = self.i + k
        return self.s[j] if j < len(self.s) else ""

    def ws(self):
        """Skip blanks, comments and line breaks; True when a line break was crossed."""
        nl = False
        s = self.s
        while self.i < len(s):
            c = s[self.i]
            if c == " " or c == "\t" and not nl:
                self.i += 1
            elif c == "\t":
                self.err("found character '\\t' that cannot start any token", ScannerError, "while scanning for the next token")
            elif c == "\n":
                self.i += 1
                nl = True
            elif c == "#" and (self.i == 0 or s[self.i - 1] in " \t\n"):
                e = s.find("\n", self.i)
                self.i = len(s) if e < 0 else e
            else:
                break
        return nl

    def blanks(self):
        while self.peek() in (" ", "\t") and self.peek():
            self.i += 1

    def is_entry(self, c):
        return self.peek() == c and self.peek(1) in ("", " ", "\n", "\t")

    def node(self, indent, inline=False):
        """Block node whose content is indented by more than `indent`."""
        tag = anchor = None
        nl = self.ws()
        while True:
            c = self.peek()
            if c == "&":
                anchor = self.word()[1:]
            elif c == "!":
                tag = self.word()
            else:
                break
            nl = self.ws() or nl
        if self.i >= len(self.s) or self.col() <= indent and not (nl and self.is_entry("-") and self.col() == indent and not inline):
            v = None
        elif self.peek() == "*":
            start = self.i
            n = self.word()[1:]
            self.blanks()
            if self.peek() == ":":
                self.i = start
                return self.mapping(self.col())
            if n not in self.anchors:
                self.err(f"found undefined alias {n!r}")
            return self.anchors[n]
        elif self.is_entry("-"):
            v = self.sequence(self.col())
        elif self.is_entry("?") or self.is_key():
            v = self.mapping(self.col(), anchor)
        elif self.peek() in "|>":
            v = self.block_scalar(indent)
        elif self.peek() in "[{":
            v = self.flow()
        elif self.peek() in "'\"":
            v = self.quoted()
        elif self.peek() in "%@`":
            self.err(f"found character {self.peek()!r} that cannot start any token", ScannerError, "while scanning for the next token")
        else:
            t = self.plain(indent)
            v = _scalar(t) if tag is None else t
        if tag is not None:
            v = self.convert(tag, v)
        if anchor is not None:
            self.anchors[anchor] = v
        return v

    def convert(self, tag, v):
        if tag == "!!str":
            return "" if v is None else v if isinstance(v, str) else str(v)
        if tag == "!!int":
            return int(v)
        if tag == "!!float":
            return float(v)
        if tag == "!!binary":
            import base64
            return base64.b64decode(v)
        if tag == "!!set":
            return set(v)
        if tag in ("!!map", "!!seq", "!", "!!bool", "!!null"):
            return _scalar(v) if isinstance(v, str) else v
        self.err(f"could not determine a constructor for the tag {tag!r}", ConstructorError)

    def word(self):
        j = self.i
        while self.peek() not in ("", " ", "\n", "\t", ",", "]", "}"):
            self.i += 1
        return self.s[j:self.i]

    def is_key(self):
        """Does an implicit key (`key: `) start here?"""
        i = self.i
        try:
            c = self.peek()
            if c in "'\"":
                self.quoted()
            elif c in "[{":
                self.flow()
            else:
                e = self.s.find("\n", i)
                line = self.s[i:len(self.s) if e < 0 else e]
                m = _re.search(r":(\s|$)", line)
                h = line.find(" #")
                return m is not None and (h < 0 or m.start() < h)
            self.blanks()
            return self.peek() == ":" and self.peek(1) in ("", " ", "\n") and "\n" not in self.s[i:self.i]
        except YAMLError:
            return False
        finally:
            self.i = i

    def sequence(self, col):
        out = []
        while self.i < len(self.s) and self.col() == col and self.is_entry("-"):
            self.i += 1
            out.append(self.node(col, True))
            self.ws()
        if self.i < len(self.s) and self.col() > col:
            self.err("expected <block end>, but found '<scalar>'", ParserError, "while parsing a block collection")
        return out

    def mapping(self, col, anchor=None):
        out = {}
        if anchor:
            self.anchors[anchor] = out
        merges = []
        while self.i < len(self.s) and self.col() == col:
            if self.is_entry("?"):
                self.i += 1
                k = self.node(col)
                self.ws()
                if not (self.col() == col and self.is_entry(":")):
                    out[k] = None
                    continue
            elif self.is_entry("-"):
                break
            else:
                if not self.is_key():
                    self.err("could not find expected ':'", ScannerError, "while scanning a simple key")
                c = self.peek()
                if c in "'\"":
                    k = self.quoted()
                elif c in "[{":
                    k = self.flow()
                elif c == "*":
                    k = self.anchors[self.word()[1:]]
                else:
                    m = _re.compile(r"[ \t]*:(?=\s|$)").search(self.s, self.i)
                    k = _scalar(self.s[self.i:m.start()])
                    self.i = m.start()
                self.blanks()
            self.i += 1
            v = self.node(col)
            try:
                hash(k)
            except TypeError:
                self.err("found unhashable key", ConstructorError, "while constructing a mapping")
            if k == "<<":
                merges += v if isinstance(v, list) else [v]
            else:
                out[k] = v
            self.ws()
        if self.i < len(self.s) and self.col() > col:
            self.err("expected <block end>, but found '<block mapping start>'", ParserError, "while parsing a block mapping")
        for m in merges:
            for k, v in m.items():
                out.setdefault(k, v)
        return out

    def plain(self, indent, flow=False):
        parts = []
        s = self.s
        blank = 0
        while True:
            j = self.i
            while self.i < len(s):
                c = s[self.i]
                if c == "\n" or c == "#" and self.i > j and s[self.i - 1] in " \t" or c == ":" and (self.peek(1) in ("", " ", "\n") or flow and self.peek(1) in ",[]{}") \
                        or flow and c in ",[]{}":
                    break
                self.i += 1
            parts.append(("\n" * (blank - 1) if blank > 1 else " " if parts else "") + s[j:self.i].rstrip())
            if self.peek() == ":" and not flow:
                self.err("mapping values are not allowed here", ScannerError)
            if self.peek() != "\n":
                break
            k = self.i
            blank = 0
            while self.i < len(s) and s[self.i] in " \n":
                blank += s[self.i] == "\n"
                self.i += 1
            if self.i >= len(s) or (not flow and self.col() <= indent) or self.peek() == "#" or (flow and self.peek() in ",[]{}"):
                self.i = k
                break
        return "".join(parts)

    def quoted(self):
        q = self.peek()
        self.i += 1
        out = []
        s = self.s
        while True:
            c = self.peek()
            if not c:
                self.err("found unexpected end of stream", ScannerError, "while scanning a quoted scalar")
            self.i += 1
            if c == q:
                if q == "'" and self.peek() == "'":
                    out.append("'")
                    self.i += 1
                    continue
                return "".join(out)
            if c == "\\" and q == '"':
                e = self.peek()
                self.i += 1
                if e in "xuU":
                    n = {"x": 2, "u": 4, "U": 8}[e]
                    out.append(chr(int(s[self.i:self.i + n], 16)))
                    self.i += n
                elif e == "\n":
                    self.blanks()
                elif e in _ESC:
                    out.append(_ESC[e])
                else:
                    self.err(f"found unknown escape character {e!r}", ScannerError, "while scanning a double-quoted scalar")
            elif c == "\n":
                while out and out[-1] in " \t":
                    out.pop()
                n = 0
                while self.peek() in (" ", "\t", "\n") and self.peek():
                    n += self.peek() == "\n"
                    self.i += 1
                out.append("\n" * n or " ")
            else:
                out.append(c)

    def flow(self):
        self.ws()
        c = self.peek()
        if c == "[":
            self.i += 1
            out = []
            while True:
                self.ws()
                if self.peek() == "]":
                    self.i += 1
                    return out
                v = self.flow()
                self.ws()
                if self.peek() == ":":
                    self.i += 1
                    v = {v: self.flow()}
                    self.ws()
                out.append(v)
                self.sep("]", "sequence")
        if c == "{":
            self.i += 1
            out = {}
            while True:
                self.ws()
                if self.peek() == "}":
                    self.i += 1
                    return out
                k = self.flow()
                self.ws()
                v = None
                if self.peek() == ":":
                    self.i += 1
                    self.ws()
                    v = None if self.peek() in ",}" else self.flow()
                out[k] = v
                self.sep("}", "mapping")
        if c in "'\"" and c:
            return self.quoted()
        if c == "*":
            return self.anchors[self.word()[1:]]
        if c == "&":
            n = self.word()[1:]
            v = self.anchors[n] = self.flow()
            return v
        if c == "!":
            t = self.word()
            return self.convert(t, self.flow())
        if not c:
            self.err("expected the node content, but found '<stream end>'", ParserError, "while parsing a flow node")
        return _scalar(self.plain(0, True))

    def sep(self, end, what):
        self.ws()
        if self.peek() == ",":
            self.i += 1
        elif self.peek() != end:
            self.err(f"expected ',' or '{end}', but got {'<stream end>' if not self.peek() else '<scalar>'!r}", ParserError, f"while parsing a flow {what}")

    def block_scalar(self, indent):
        style = self.peek()
        self.i += 1
        chomp, ind = "", None
        while self.peek() and self.peek() in "+-0123456789":
            if self.peek().isdigit():
                ind = max(indent, 0) + int(self.peek())
            else:
                chomp = self.peek()
            self.i += 1
        e = self.s.find("\n", self.i)
        if e < 0:
            self.i = len(self.s)
            return ""
        self.i = e + 1
        lines = []
        while self.i < len(self.s):
            e = self.s.find("\n", self.i)
            e = len(self.s) if e < 0 else e
            line = self.s[self.i:e]
            k = len(line) - len(line.lstrip(" "))
            if line.strip(" "):
                if ind is None:
                    if k <= indent:
                        break
                    ind = k
                if k < ind:
                    break
            lines.append(line[ind:] if ind is not None else line.lstrip(" "))
            self.i = min(e + 1, len(self.s))
        n = 0
        while lines and not lines[-1]:
            lines.pop()
            n += 1
        if style == "|":
            t = "\n".join(lines)
        else:
            t, prev = "", None
            for l in lines:
                more = l[:1] in (" ", "\t")
                if prev is None:
                    t = l
                elif not l:
                    t += "\n"
                elif more or prev[:1] in (" ", "\t"):
                    t += "\n" + l
                elif not prev:
                    t += l
                else:
                    t += " " + l
                prev = l
        return t + ("" if chomp == "-" or not lines else "\n" * (n + 1) if chomp == "+" else "\n")


def _read(stream):
    s = stream.read() if hasattr(stream, "read") else stream
    if isinstance(s, (bytes, bytearray)):
        s = bytes(s).decode()
    return s.replace("\r\n", "\n").lstrip("\ufeff")


def safe_load_all(stream):
    text = _read(stream)
    docs = _re.split(r"(?m)^---(?= *$)", text)
    if not _re.sub(r"(?m)^\s*(#.*)?$", "", docs[0]).strip():
        docs = docs[1:]
    for d in docs:
        p = _Parser(d)
        try:
            v = p.node(-1)
            p.ws()
            if p.i < len(p.s):
                p.err("expected '<document start>', but found '<block mapping start>'")
        except (YAMLError, KeyError, TypeError) as e:
            if _re.search(r"(?m)^\.\.\.|^---[ \t]*\S|^ *(?:- +)*\?(?: |$)|(?:^|[ \[,{])[!&]", text):
                _refuse("a document with a tag, an anchor, a key after `?` `...` or something after `---`")
            if isinstance(e, YAMLError):
                raise
            raise YAMLError(f"found an undefined alias or an unhashable key: {e}") from None
        _check(d)
        yield v


def safe_load(stream):
    docs = list(safe_load_all(stream))
    if len(docs) > 1:
        raise MarkedYAMLError("expected a single document in the stream", None, "but found another document")
    return docs[0] if docs else None


def load(stream, Loader):
    return safe_load(stream)


full_load = safe_load
load_all = lambda stream, Loader: safe_load_all(stream)
_WIDTH = 80


def _dump_str(s, flow, wide):
    if not (s.isascii() or wide) or not s.isprintable():
        _refuse("a text with a line break or characters that are written as escapes")
    try:
        text = _scalar(s) is s
    except ValueError:  # like a date, but the month is 13
        text = False
    if not s or not text or s in ("=", "<<", "~") or s[0] in "!&*|>'\"%@`#,[]{}" or s[0] in "-?:" and (len(s) == 1 or s[1] == " ") or s != s.strip() \
            or ": " in s or " #" in s or s.endswith(":") or s.startswith(("---", "...")) or any(c in s for c in (",[]{}?" if flow else ())) or (
            flow and (":" in s or s[0] == "-" and s[1:2] in ("", " ", ",", "[", "]", "{", "}"))):
        return "'" + s.replace("'", "''") + "'"
    return s


def _represent(v, flow, wide, python, seen):
    """The text of a scalar, None for a list or a dictionary with something in it."""
    t = type(v)
    if v is None:
        return "null"
    if t is bool:
        return "true" if v else "false"
    if t is str:
        return _dump_str(v, flow, wide)
    if t is int:
        return str(v)
    if t is float:
        r = repr(v).lower()
        return ".nan" if v != v else ".inf" if r == "inf" else "-.inf" if r == "-inf" else r.replace("e", ".0e", 1) if "." not in r and "e" in r else r
    if t in (bytes, set) or python and t not in (list, dict, _dt.date, _dt.datetime):
        _refuse(f"an object of type {t.__name__}")
    if t not in (list, dict, tuple, _dt.date, _dt.datetime):
        raise RepresenterError(f"cannot represent an object: {v!r}")
    if t is not tuple or v:
        if id(v) in seen:
            _refuse("an object that is there more than once, for which PyYAML writes an alias")
        seen[id(v)] = v
    if t is _dt.datetime and flow:
        _refuse("a time in brackets")
    if t is _dt.date or t is _dt.datetime:
        return v.isoformat() if t is _dt.date else v.isoformat(" ")
    return None if v else "{}" if t is dict else "[]"


def _emit(v, ind, out, opt):
    sort, *how = opt
    items = v.items() if type(v) is dict else v
    if type(v) is dict and sort:
        try:
            items = sorted(items)
        except TypeError:
            pass
    first = True
    for x in items:
        lead = "" if first and out and not out[-1].endswith("\n") else " " * ind
        first = False
        if type(v) is dict:
            k, x = x
            key = _represent(k, *how)
            if key is None or len(key) > 120:
                _refuse("a list, a dictionary or a long text as a key")
            out.append(lead + key + ":")
        else:
            out.append(lead + "-")
        t = _represent(x, *how)
        if t is not None:
            out.append(" " + t + "\n")
        else:
            out.append("\n" if type(v) is dict else " ")
            _emit(x, ind + 2 if type(x) is dict or type(v) is not dict else ind, out, opt)


def _flow(v, opt):
    sort, *how = opt
    t = _represent(v, *how)
    if t is not None:
        return t
    if type(v) is not dict:
        return "[" + ", ".join([_flow(x, opt) for x in v]) + "]"
    items = v.items()
    if sort:
        try:
            items = sorted(items)
        except TypeError:
            pass
    return "{" + ", ".join([f"{_flow(k, opt)}: {_flow(x, opt)}" for k, x in items]) + "}"


def _dump(data, stream, python, default_flow_style=False, sort_keys=True, explicit_start=False, allow_unicode=None, width=None, **kw):
    if kw or default_flow_style is None or width is not None and width < _WIDTH:
        _refuse(f"dump with {[*kw] or 'default_flow_style=None or a small width'}")
    opt = sort_keys, bool(default_flow_style) and type(data) in (list, dict, tuple), allow_unicode, python, {}
    out = ["---\n"] if explicit_start else []
    t = _represent(data, *opt[1:])
    if t is not None:
        if explicit_start:
            out = ["--- "]
        out.append(t + "\n" + ("...\n" if type(data) not in (list, dict, tuple) and t[0] != "'" else ""))
    elif default_flow_style:
        opt[-1].clear()
        out = ["--- "] if explicit_start else []
        out.append(_flow(data, opt) + "\n")
    else:
        _emit(data, 0, out, opt)
    s = "".join(out)
    if any([len(l) > _WIDTH and (opt[1] or " " in l[_WIDTH:]) for l in s.split("\n")]):
        _refuse(f"a line that PyYAML folds after {_WIDTH} characters")
    if stream is None:
        return s
    stream.write(s)


def safe_dump(data, stream=None, **kw):
    return _dump(data, stream, False, **kw)


def dump(data, stream=None, Dumper=None, **kw):
    return _dump(data, stream, Dumper is not SafeDumper, **kw)
