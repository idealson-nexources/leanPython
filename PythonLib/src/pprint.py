import dataclasses as _dc
import sys as _sys


def pprint(object, stream=None, indent=1, width=80, depth=None, *, compact=False, sort_dicts=True, underscore_numbers=False):
    PrettyPrinter(indent, width, depth, stream, compact=compact, sort_dicts=sort_dicts, underscore_numbers=underscore_numbers).pprint(object)


def pformat(object, indent=1, width=80, depth=None, *, compact=False, sort_dicts=True, underscore_numbers=False):
    return PrettyPrinter(indent, width, depth, compact=compact, sort_dicts=sort_dicts, underscore_numbers=underscore_numbers).pformat(object)


def pp(object, *a, sort_dicts=False, **kw):
    pprint(object, *a, sort_dicts=sort_dicts, **kw)


def saferepr(object):
    return PrettyPrinter()._repr(object, 1)


class _Key:
    def __init__(self, x):
        self.x = x

    def __lt__(self, o):
        try:
            return self.x < o.x
        except TypeError:
            return (str(type(self.x)), id(self.x)) < (str(type(o.x)), id(o.x))


class PrettyPrinter:
    def __init__(self, indent=1, width=80, depth=None, stream=None, *, compact=False, sort_dicts=True, underscore_numbers=False):
        if indent < 0:
            raise ValueError("indent must be >= 0")
        if depth is not None and depth <= 0:
            raise ValueError("depth must be > 0")
        if not width:
            raise ValueError("width must be != 0")
        self._ind, self._width, self._depth, self._stream = int(indent), int(width), depth, stream
        self._compact, self._sort, self._under, self._active = bool(compact), sort_dicts, underscore_numbers, set()

    def pprint(self, x):
        (self._stream or _sys.stdout).write(self.pformat(x) + "\n")

    def pformat(self, x):
        return self._fmt(x, 0, 0, 0)

    def isreadable(self, x):
        s = self._repr(x, 0)
        return "<" not in s

    def isrecursive(self, x):
        return "<Recursion on" in self._repr(x, 0)

    def format(self, x, context, maxlevels, level):
        return self._repr(x, level), True, False

    def _items(self, d):
        return sorted(d.items(), key=lambda kv: (_Key(kv[0]), _Key(kv[1]))) if self._sort else list(d.items())

    def _repr(self, x, level):
        """One-line form."""
        t = type(x)
        if t is int:
            return f"{x:_d}" if self._under else repr(x)
        kind = next((k for k in (dict, list, tuple) if isinstance(x, k) and t.__repr__ is k.__repr__), None)
        if kind is None:
            return repr(x)
        if not x:
            return repr(x)
        if self._depth is not None and level >= self._depth:
            return {dict: "{...}", list: "[...]", tuple: "(...)"}[kind]
        if id(x) in self._active:
            return f"<Recursion on {t.__name__} with id={id(x)}>"
        self._active.add(id(x))
        try:
            r = lambda y: self._repr(y, level + 1)
            if kind is dict:
                return "{" + ", ".join(f"{r(k)}: {r(v)}" for k, v in self._items(x)) + "}"
            s = ", ".join(map(r, x))
            return f"[{s}]" if kind is list else f"({s},)" if len(x) == 1 else f"({s})"
        finally:
            self._active.discard(id(x))

    def _fmt(self, x, ind, allow, level):
        """Text of `x` starting at column `ind`, leaving `allow` columns free after it."""
        rep = self._repr(x, level)
        if id(x) in self._active or len(rep) <= self._width - ind - allow or self._depth is not None and level >= self._depth:
            return rep
        self._active.add(id(x))
        try:
            return self._long(x, rep, ind, allow, level + 1)
        finally:
            self._active.discard(id(x))

    def _long(self, x, rep, ind, allow, level):
        t = type(x)
        r = t.__repr__
        name = t.__name__
        if _dc.is_dataclass(x) and not isinstance(x, type) and t.__dataclass_params__.repr and getattr(r, "__wrapped__", None) is not None:
            i = ind + len(name) + 1
            return f"{name}({self._pairs([(f.name, getattr(x, f.name)) for f in _dc.fields(x) if f.repr], i, allow, level, '=')})"
        if r is dict.__repr__ and x:
            pad = " " * (self._ind - 1)
            i = ind + self._ind
            return "{" + pad + self._pairs([(self._repr(k, level), v) for k, v in self._items(x)], i, allow + 1, level, ": ") + "}"
        if r is list.__repr__:
            return "[" + self._seq(x, ind, allow + 1, level) + "]"
        if r is tuple.__repr__:
            e = ",)" if len(x) == 1 else ")"
            return "(" + self._seq(x, ind, allow + len(e), level) + e
        if r in (set.__repr__, frozenset.__repr__) and x:
            a, b = ("{", "}") if t is set else (name + "({", "})")
            return a + self._seq(sorted(x, key=_Key), ind + (0 if t is set else len(name) + 1), allow + len(b), level) + b
        if r is str.__repr__ and x:
            return self._text(x, ind, allow, level)
        if r in (bytes.__repr__, bytearray.__repr__) and len(x) > 4:
            ba = r is bytearray.__repr__
            par = ba or level == 1
            i = ind + (10 if ba else 0) + par
            w, n = self._width - i, len(x) // 4 * 4
            out, cur = [], b""
            for k in range(0, len(x), 4):
                part = bytes(x[k:k + 4])
                if cur and len(repr(cur + part)) > w - (allow + par if k == n else 0):
                    out.append(repr(cur))
                    cur = part
                else:
                    cur += part
            out.append(repr(cur))
            return ("bytearray(" if ba else "(" if par else "") + ("\n" + " " * i).join(out) + (")" if par else "")
        if name == "OrderedDict" and x:
            i = ind + len(name) + 1
            return f"{name}({self._seq_items(list(x.items()), i, allow + 1, level)})"
        if name == "defaultdict" and x:
            i = ind + len(name) + 1
            return f"{name}({self._repr(x.default_factory, level)},\n{' ' * i}{self._long(dict(x), '', i, allow + 1, level)})"
        if name == "Counter" and x:
            pairs = [(self._repr(k, level), v) for k, v in x.most_common()]
            return f"{name}({{{' ' * (self._ind - 1)}{self._pairs(pairs, ind + len(name) + 1 + self._ind, allow + 2, level, ': ')}}})"
        if name == "deque" and x:
            i = ind + len(name) + 1
            tail = "])" if x.maxlen is None else f"],\n{' ' * i}maxlen={x.maxlen})"
            return f"{name}([{self._seq(list(x), i, 2 if x.maxlen is None else 2, level)}{tail}"
        if name == "SimpleNamespace":
            i = ind + 10
            return f"namespace({self._pairs(list(x.__dict__.items()), i, allow, level, '=')})"
        return rep

    def _seq_items(self, items, ind, allow, level):
        return "[" + self._seq(items, ind, allow + 1, level) + "]"

    def _pairs(self, items, ind, allow, level, sep):
        out = []
        for i, (k, v) in enumerate(items):
            last = i == len(items) - 1
            out.append(k + sep + self._fmt(v, ind + len(k) + len(sep), allow if last else 1, level))
        return (",\n" + " " * ind).join(out)

    def _seq(self, xs, ind, allow, level):
        xs = list(xs)
        i = ind + self._ind
        pad = " " * (self._ind - 1)
        if not self._compact:
            return pad + (",\n" + " " * i).join(self._fmt(x, i, allow if k == len(xs) - 1 else 1, level) for k, x in enumerate(xs))
        out, line, width, room = [], "", self._width - i + 1, self._width - i + 1
        for k, x in enumerate(xs):
            last = k == len(xs) - 1
            if last:
                room -= allow
                width -= allow
            s = self._repr(x, level)
            w = len(s) + 2
            if width < w:
                width = room
                if line:
                    out.append(line)
                    line = ""
            if width >= w:
                width -= w
                line = line + ", " + s if line else s
                continue
            if line:
                out.append(line)
                line = ""
            out.append(self._fmt(x, i, allow if last else 1, level))
        if line:
            out.append(line)
        return pad + (",\n" + " " * i).join(out)

    def _text(self, x, ind, allow, level):
        chunks = []
        lines = x.splitlines(True)
        par = level == 1
        if par:
            ind += 1
            allow += 1
        w1 = w = self._width - ind
        for i, line in enumerate(lines):
            rep = repr(line)
            if i == len(lines) - 1:
                w1 -= allow
            if len(rep) <= w1:
                chunks.append(rep)
                continue
            parts, k = [], 0
            while k < len(line):  # words followed by their white space
                j = k
                while j < len(line) and not line[j].isspace():
                    j += 1
                while j < len(line) and line[j].isspace():
                    j += 1
                parts.append(line[k:j])
                k = j
            cur = ""
            w2 = w
            for j, part in enumerate(parts):
                if j == len(parts) - 1 and i == len(lines) - 1:
                    w2 -= allow
                if len(repr(cur + part)) > w2:
                    if cur:
                        chunks.append(repr(cur))
                    cur = part
                else:
                    cur += part
            if cur:
                chunks.append(repr(cur))
        if len(chunks) == 1:
            return repr(x)
        return ("(" if par else "") + ("\n" + " " * ind).join(chunks) + (")" if par else "")
