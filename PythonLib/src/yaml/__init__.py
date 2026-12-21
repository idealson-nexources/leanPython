"""YAML 1.1 loader and dumper for the constructs used by configuration files."""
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
class SafeLoader: pass
class SafeDumper: pass


Loader = FullLoader = CSafeLoader = SafeLoader
Dumper = CSafeDumper = SafeDumper
_INT = _re.compile(r"[-+]?(0b[01_]+|0x[0-9a-fA-F_]+|0o?[0-7_]*|[1-9][0-9_]*)$")
_FLOAT = _re.compile(r"[-+]?([0-9][0-9_]*\.[0-9_]*([eE][-+][0-9]+)?|\.[0-9][0-9_]*([eE][-+][0-9]+)?)$")
_DATE = _re.compile(r"\d{4}-\d\d-\d\d$")
_STAMP = _re.compile(r"\d{4}-\d\d?-\d\d?([Tt]|[ \t]+)\d\d?:\d\d:\d\d(\.\d*)?([ \t]*(Z|[-+]\d\d?(:\d\d)?))?$")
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
        return sg * (int(t, 0) if t[:2] in ("0x", "0b", "0o") else int(t, 8) if t[0] == "0" and len(t) > 1 else int(t))
    if _FLOAT.match(s):
        return float(s.replace("_", ""))
    if s.lower() in (".inf", "+.inf", "-.inf"):
        return float("-inf" if s[0] == "-" else "inf")
    if s.lower() == ".nan":
        return float("nan")
    if _DATE.match(s):
        return _dt.date.fromisoformat(s)
    if _STAMP.match(s):
        return _dt.datetime.fromisoformat(s)
    return s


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
    docs = _re.split(r"(?m)^---(?=\s|$)", _re.sub(r"(?m)^\.\.\.\s*$", "---", text))
    if len(docs) > 1 and not _re.sub(r"(?m)^\s*(#.*|%.*)?$", "", docs[0]).strip():
        docs = docs[1:]
    for d in docs:
        p = _Parser(d)
        v = p.node(-1)
        p.ws()
        if p.i < len(p.s):
            p.err("expected '<document start>', but found '<block mapping start>'")
        yield v


def safe_load(stream):
    docs = list(safe_load_all(stream))
    if len(docs) > 1:
        raise MarkedYAMLError("expected a single document in the stream", None, "but found another document")
    return docs[0] if docs else None


def load(stream, Loader=None):
    return safe_load(stream)


full_load = safe_load
load_all = lambda stream, Loader=None: safe_load_all(stream)


def _dump_str(s, flow=False):
    if s == "" or _scalar(s) is not s and not isinstance(_scalar(s), str) or s in ("=", "<<"):
        return "'" + s + "'"
    if not s.isprintable():
        out = {"\n": "\\n", "\t": "\\t", "\r": "\\r", '"': '\\"', "\\": "\\\\", "\0": "\\0"}
        if set(s) - {"\n"} and "".join(s.split("\n")).isprintable() and "\n" in s and not s.startswith((" ", "\n")):
            return "'" + s.replace("'", "''").replace("\n", "\n\n") + "'"
        return '"' + "".join(out.get(c) or (c if c.isprintable() else f"\\x{ord(c):02x}" if ord(c) < 256 else f"\\u{ord(c):04x}") for c in s) + '"'
    if s[0] in "!&*|>'\"%@`#,[]{}" or s[0] in "-?:" and (len(s) == 1 or s[1] == " ") or s != s.strip() or ": " in s or " #" in s or s.endswith(":") \
            or s.startswith(("---", "...")) or flow and any(c in s for c in ",[]{}?:"):
        return "'" + s.replace("'", "''") + "'"
    return s


def _dump_scalar(v, flow=False):
    if v is None:
        return "null"
    if v is True or v is False:
        return "true" if v else "false"
    if isinstance(v, str):
        return _dump_str(str(v), flow)
    if isinstance(v, float):
        if v != v:
            return ".nan"
        if v in (float("inf"), float("-inf")):
            return ".inf" if v > 0 else "-.inf"
        r = repr(v).lower()
        return r.replace("e", ".0e", 1) if "." not in r and "e" in r else r
    if isinstance(v, int):
        return str(int(v))
    if isinstance(v, (_dt.date, _dt.datetime)):
        return v.isoformat(*(" ",) if isinstance(v, _dt.datetime) else ())
    if isinstance(v, bytes):
        import base64
        return "!!binary |\n  " + base64.b64encode(v).decode()
    raise YAMLError(("cannot represent an object", v))


def _emit(v, ind, out, step, sort, flow):
    if isinstance(v, dict):
        if not v or flow:
            return out.append(_flow(v, sort) + "\n")
        items = v.items()
        if sort:
            try:
                items = sorted(items)
            except TypeError:
                pass
        first = True
        for k, x in items:
            out.append(("" if first and out and not out[-1].endswith("\n") else " " * ind) + _dump_scalar(k) + ":")
            first = False
            if isinstance(x, dict) and x and not flow:
                out.append("\n")
                _emit(x, ind + step, out, step, sort, flow)
            elif isinstance(x, (list, tuple)) and x and not flow:
                out.append("\n")
                _emit(x, ind, out, step, sort, flow)
            else:
                out.append(" ")
                _emit(x, ind + step, out, step, sort, flow)
    elif isinstance(v, (list, tuple)):
        if not v or flow:
            return out.append(_flow(v, sort) + "\n")
        first = True
        for x in v:
            out.append(("" if first and out and not out[-1].endswith("\n") else " " * ind) + "- ")
            first = False
            _emit(x, ind + 2, out, step, sort, flow)
    else:
        out.append(_dump_scalar(v).replace("\n\n", "\n\n" + " " * ind) + "\n")


def _flow(v, sort):
    if isinstance(v, dict):
        return "{" + ", ".join(f"{_dump_scalar(k, True)}: {_flow(x, sort)}" for k, x in (sorted(v.items()) if sort else v.items())) + "}"
    if isinstance(v, (list, tuple)):
        return "[" + ", ".join(_flow(x, sort) for x in v) + "]"
    return _dump_scalar(v, True)


def safe_dump(data, stream=None, *, default_flow_style=False, indent=None, sort_keys=True, explicit_start=False, width=None, allow_unicode=None, **kw):
    out = ["---\n"] if explicit_start else []
    _emit(data, 0, out, indent or 2, sort_keys, bool(default_flow_style))
    s = "".join(out)
    if not isinstance(data, (dict, list, tuple)):
        s += "...\n"
    if stream is None:
        return s
    stream.write(s)


def dump(data, stream=None, Dumper=None, **kw):
    return safe_dump(data, stream, **kw)
