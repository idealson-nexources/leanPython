"""Regular expressions."""
import _re
import enum as _enum
from types import MappingProxyType as _MP


@_enum.global_enum
class RegexFlag(_enum.IntFlag, boundary=_enum.KEEP):
    NOFLAG = 0
    ASCII = A = 256
    IGNORECASE = I = 2
    LOCALE = L = 4
    UNICODE = U = 32
    MULTILINE = M = 8
    DOTALL = S = 16
    VERBOSE = X = 64
    DEBUG = 128
    __str__ = object.__str__


class error(Exception):
    def __init__(self, msg, pattern=None, pos=None):
        self.msg = msg
        self.pattern = pattern
        self.pos = pos
        self.lineno = self.colno = None
        if pattern is not None and pos is not None:
            nl = "\n" if isinstance(pattern, str) else b"\n"
            msg = f"{msg} at position {pos}"
            self.lineno = pattern.count(nl, 0, pos) + 1
            self.colno = pos - pattern.rfind(nl, 0, pos)
            if nl in pattern:
                msg = f"{msg} (line {self.lineno}, column {self.colno})"
        super().__init__(msg)


PatternError = error


class Match:
    def __init__(self, pat, string, spans, pos, endpos):
        self.re = pat
        self.string = string
        self._s = spans
        self.pos = pos
        self.endpos = endpos

    def _idx(self, g):
        if isinstance(g, str):
            if g not in self.re.groupindex:
                raise IndexError("no such group")
            return self.re.groupindex[g]
        if not 0 <= g < len(self._s):
            raise IndexError("no such group")
        return g

    def _get(self, g, default=None):
        s = self._s[self._idx(g)]
        return default if s is None else self.re._cut(self.string, s[0], s[1])

    def group(self, *gs):
        if not gs:
            return self._get(0)
        if len(gs) == 1:
            return self._get(gs[0])
        return tuple(self._get(g) for g in gs)

    def __getitem__(self, g):
        return self._get(g)

    def groups(self, default=None):
        return tuple(self._get(i, default) for i in range(1, len(self._s)))

    def groupdict(self, default=None):
        return {n: self._get(i, default) for n, i in self.re.groupindex.items()}

    def span(self, g=0):
        s = self._s[self._idx(g)]
        return (-1, -1) if s is None else s

    def start(self, g=0):
        return self.span(g)[0]

    def end(self, g=0):
        return self.span(g)[1]

    def expand(self, template):
        return _expand(template, self)

    @property
    def lastindex(self):
        best = None
        for i, s in enumerate(self._s):
            if i and s is not None and (best is None or s[1] > self._s[best][1]):
                best = i
        return best

    @property
    def lastgroup(self):
        i = self.lastindex
        return next((n for n, j in self.re.groupindex.items() if j == i), None)

    @property
    def regs(self):
        return tuple((-1, -1) if s is None else s for s in self._s)

    def __bool__(self):
        return True

    def __repr__(self):
        return f"<re.Match object; span={self.span()!r}, match={self.group()!r}>"


def _expand(template, m):
    """Substitute group references and escapes in a replacement string."""
    if isinstance(template, bytes):
        return _expand_text(template.decode("latin-1"), lambda g: (m._get(g) or b"").decode("latin-1")).encode("latin-1")
    return _expand_text(template, lambda g: m._get(g) or "")


def _expand_text(t, get):
    if "\\" not in t:
        return t
    out = []
    i = 0
    n = len(t)
    while i < n:
        c = t[i]
        i += 1
        if c != "\\" or i >= n:
            out.append(c)
            continue
        c = t[i]
        i += 1
        if c == "g" and i < n and t[i] == "<":
            j = t.index(">", i)
            name = t[i + 1:j]
            out.append(get(int(name) if name.isdigit() else name))
            i = j + 1
        elif c.isdigit():
            num = c
            if c != "0" and i < n and t[i].isdigit():
                num += t[i]
                i += 1
            if c == "0":
                out.append("\0")
            else:
                try:
                    out.append(get(int(num)))
                except IndexError:
                    raise error(f"invalid group reference {num}") from None
        elif c in "abfnrtv\\":
            out.append({"a": "\a", "b": "\b", "f": "\f", "n": "\n", "r": "\r", "t": "\t", "v": "\v", "\\": "\\"}[c])
        elif c.isalpha():
            raise error(f"bad escape \\{c}")
        else:
            out.append("\\" + c)
    return "".join(out)


class Pattern:
    def __init__(self, pattern, flags):
        self._bytes = isinstance(pattern, bytes)
        self._src = pattern.decode("latin-1") if self._bytes else pattern
        self._in = int(flags)
        try:
            self.groups, names, f = _re.compile(self._src, self._in)
            self.groupindex = _MP(names)
        except ValueError as e:
            msg, _, pos = str(e).rpartition(" at position ")
            raise (error(msg, pattern, int(pos)) if msg else error(str(e), pattern)) from None
        self.pattern = pattern
        self.flags = f if self._bytes else f | 32 if not f & 256 else f

    def _text(self, s):
        if self._bytes:
            if isinstance(s, str):
                raise TypeError("cannot use a bytes pattern on a string-like object")
            return bytes(s).decode("latin-1")
        if not isinstance(s, str):
            if isinstance(s, (bytes, bytearray)):
                raise TypeError("cannot use a string pattern on a bytes-like object")
            raise TypeError(f"expected string or bytes-like object, got '{type(s).__name__}'")
        return s

    def _cut(self, s, a, b):
        return s[a:b]

    def _run(self, string, pos, endpos, mode):
        t = self._text(string)
        n = len(t)
        end = n if endpos is None else max(0, min(endpos, n))
        pos = max(0, pos)
        if pos > end:
            return None
        r = _re.exec(self._src, self._in, t, pos, end, mode)
        return None if r is None else Match(self, string, r, pos, end)

    def match(self, string, pos=0, endpos=None):
        return self._run(string, pos, endpos, 0)

    def search(self, string, pos=0, endpos=None):
        return self._run(string, pos, endpos, 1)

    def fullmatch(self, string, pos=0, endpos=None):
        return self._run(string, pos, endpos, 2)

    def finditer(self, string, pos=0, endpos=None):
        n = len(string)
        end = n if endpos is None else min(endpos, n)
        last = -1
        while pos <= end:
            m = self._run(string, pos, endpos, 1)
            if m is None:
                return
            a, b = m.span()
            if a == b == last:
                # two empty matches may not be at the same place
                m = self._run(string, a, endpos, 3)
                if m is None:
                    pos = a + 1
                    last = -1
                    continue
                b = m.end()
            yield m
            pos = b
            last = b if a == b else -1

    def findall(self, string, pos=0, endpos=None):
        empty = b"" if self._bytes else ""
        out = []
        for m in self.finditer(string, pos, endpos):
            if self.groups == 0:
                out.append(m.group())
            elif self.groups == 1:
                out.append(m._get(1, empty))
            else:
                out.append(m.groups(empty))
        return out

    def split(self, string, maxsplit=0):
        out = []
        last = 0
        for i, m in enumerate(self.finditer(string)):
            if maxsplit and i >= maxsplit:
                break
            out.append(string[last:m.start()])
            out.extend(m.groups())
            last = m.end()
        out.append(string[last:])
        return out

    def subn(self, repl, string, count=0):
        out = []
        last = n = 0
        fn = repl if callable(repl) else None
        for m in self.finditer(string):
            if count and n >= count:
                break
            out.append(string[last:m.start()])
            out.append(fn(m) if fn else _expand(repl, m))
            last = m.end()
            n += 1
        out.append(string[last:])
        return (b"" if self._bytes else "").join(out), n

    def sub(self, repl, string, count=0):
        return self.subn(repl, string, count)[0]

    def scanner(self, string):
        return self.finditer(string)

    def __repr__(self):
        fs = [n for n, v in (("IGNORECASE", 2), ("MULTILINE", 8), ("DOTALL", 16), ("VERBOSE", 64), ("ASCII", 256)) if self.flags & v]
        return f"re.compile({self.pattern!r}{', ' + '|'.join('re.' + f for f in fs) if fs else ''})"

    def __eq__(self, o):
        return isinstance(o, Pattern) and self.pattern == o.pattern and self.flags == o.flags

    def __hash__(self):
        return hash((self.pattern, self.flags))

    def __class_getitem__(cls, item):
        from types import GenericAlias
        return GenericAlias(cls, item)

    def __copy__(self):
        return self

    def __deepcopy__(self, memo):
        return self


_cache = {}


def compile(pattern, flags=0):
    if isinstance(pattern, Pattern):
        if flags:
            raise ValueError("cannot process flags argument with a compiled pattern")
        return pattern
    key = (type(pattern), pattern, int(flags))
    p = _cache.get(key)
    if p is None:
        if len(_cache) > 512:
            _cache.clear()
        p = _cache[key] = Pattern(pattern, flags)
    return p


def match(pattern, string, flags=0):
    return compile(pattern, flags).match(string)


def fullmatch(pattern, string, flags=0):
    return compile(pattern, flags).fullmatch(string)


def search(pattern, string, flags=0):
    return compile(pattern, flags).search(string)


def sub(pattern, repl, string, count=0, flags=0):
    return compile(pattern, flags).sub(repl, string, count)


def subn(pattern, repl, string, count=0, flags=0):
    return compile(pattern, flags).subn(repl, string, count)


def split(pattern, string, maxsplit=0, flags=0):
    return compile(pattern, flags).split(string, maxsplit)


def findall(pattern, string, flags=0):
    return compile(pattern, flags).findall(string)


def finditer(pattern, string, flags=0):
    return compile(pattern, flags).finditer(string)


def purge():
    _cache.clear()


def escape(pattern):
    sp = "()[]{}?*+-|^$\\.&~# \t\n\r\v\f"
    if isinstance(pattern, bytes):
        return escape(pattern.decode("latin-1")).encode("latin-1")
    return "".join("\\" + c if c in sp else c for c in pattern)
