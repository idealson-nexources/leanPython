"""The SQL subset of LeanPython's sqlite3: parser, evaluation of expressions, storage and statements."""
import os
import random
import re
from _sqlite3 import _file
from _sqlite3._errors import DatabaseError, IntegrityError, NotSupportedError, OperationalError, ProgrammingError

_TOKEN = re.compile(r"""\s+|--[^\n]*|/\*.*?\*/|(?P<blob>[xX]'[0-9a-fA-F]*')|(?P<str>'(?:[^']|'')*')|(?P<qid>"(?:[^"]|"")*"|`[^`]*`|\[[^\]]*\])"""
                    r"""|(?P<num>0[xX][0-9a-fA-F]+|(?:\d+\.?\d*|\.\d+)(?:[eE][+-]?\d+)?)|(?P<par>\?\d*|[:@$][A-Za-z_]\w*)|(?P<id>[A-Za-z_]\w*)"""
                    r"""|(?P<op>\|\||<=|>=|<>|!=|==|<<|>>|[-+*/%=<>(),.;&|~])""", re.S)
_RESERVED = set("SELECT FROM WHERE ORDER GROUP LIMIT AND OR NOT NULL VALUES INTO SET TABLE INDEX CREATE INSERT UPDATE DELETE DROP HAVING UNION JOIN ON "
                "DISTINCT AS IN IS BETWEEN CASE WHEN THEN ELSE PRIMARY UNIQUE CHECK DEFAULT REFERENCES CONSTRAINT FOREIGN".split())
_AGG = {"count", "sum", "avg", "total", "group_concat", "min", "max"}


def tokenize(sql):
    out, i = [], 0
    while i < len(sql):
        m = _TOKEN.match(sql, i)
        if m is None:
            raise OperationalError(f'unrecognized token: "{sql[i:].split()[0]}"')
        if m.lastgroup:
            out.append((m.lastgroup, m.group(), i, m.end()))
        i = m.end()
    return out


def split(sql):
    """Token lists of the statements of a script."""
    out, cur = [], []
    for t in tokenize(sql):
        if t[1] == ";" and t[0] == "op":
            if cur:
                out.append(cur)
            cur = []
        else:
            cur.append(t)
    return out + [cur] if cur else out


class Column:
    def __init__(self, name, type):
        self.name, self.type, self.notnull, self.default, self.affinity = name, type, False, None, affinity(type)


def affinity(t):
    t = t.upper()
    if "INT" in t:
        return "INTEGER"
    if any(x in t for x in ("CHAR", "CLOB", "TEXT")):
        return "TEXT"
    if not t or "BLOB" in t:
        return "BLOB"
    if any(x in t for x in ("REAL", "FLOA", "DOUB")):
        return "REAL"
    return "NUMERIC"


def number(s):
    """The number a text denotes completely, else None."""
    s = s.strip()
    try:
        if re.fullmatch(r"[+-]?\d+", s) and -(1 << 63) <= int(s) < 1 << 63:
            return int(s)
        return float(s) if re.fullmatch(r"[+-]?(\d+\.?\d*|\.\d+)([eE][+-]?\d+)?", s) else None
    except ValueError:
        return None


def coerce(v, aff):
    if v is None or type(v) is bytes or aff == "BLOB":
        return v
    if aff == "TEXT":
        return v if type(v) is str else text(v)
    if type(v) is str:
        n = number(v)
        if n is None:
            return v
        v = n
    if aff == "REAL":
        return float(v)
    return int(v) if type(v) is float and v == v and abs(v) < 1 << 53 and v == int(v) else v


def text(v):
    if v is None or type(v) is str:
        return v
    if type(v) is bytes:
        return v.decode("utf-8", "replace")
    if type(v) is float:
        if v in (float("inf"), float("-inf")):
            return "Inf" if v > 0 else "-Inf"
        s = f"{v:.15g}"
        if "e" in s:
            m, e = s.split("e")
            return (m if "." in m else m + ".0") + "e" + e
        return s if "." in s else s + ".0"
    return str(v)


def arith(v):
    if v is None or type(v) in (int, float):
        return v
    m = re.match(r"\s*[+-]?(\d+\.?\d*([eE][+-]?\d+)?|\.\d+([eE][+-]?\d+)?)", text(v))
    return 0 if m is None else number(m.group())


def key(v):
    """Sort key following the ordering NULL < numbers < text < blobs."""
    return (0, 0) if v is None else (2, v.encode()) if type(v) is str else (3, v) if type(v) is bytes else (1, v)


def true(v):
    v = arith(v)
    return None if v is None else v != 0


class Index:
    def __init__(self, name, table, cols, unique, sql):
        self.name, self.table, self.cols, self.unique, self.sql = name, table, cols, unique, sql
        self.map = {}

    def key(self, row):
        return tuple(key(row[c]) for c in self.cols)


class Table:
    def __init__(self, name, cols, sql):
        self.name, self.cols, self.sql = name, cols, sql
        self.pk = None
        self.indexes, self.checks = [], []
        self.rows, self.sorted, self.last = {}, True, 0

    def col(self, name):
        n = name.lower()
        for i, c in enumerate(self.cols):
            if c.name.lower() == n:
                return i
        return -1

    def put(self, rowid, row):
        if rowid not in self.rows and rowid <= self.last and self.rows:
            self.sorted = False
        self.last = max(self.last, rowid)
        self.rows[rowid] = row
        for x in self.indexes:
            if x.unique:
                x.map[x.key(row)] = rowid

    def drop(self, rowid):
        row = self.rows.pop(rowid)
        for x in self.indexes:
            if x.unique and x.map.get(x.key(row)) == rowid:
                del x.map[x.key(row)]
        if rowid == self.last:
            self.last = max(self.rows, default=0)
        return row

    def items(self):
        if not self.sorted:
            self.rows = dict(sorted(self.rows.items()))
            self.sorted = True
        return list(self.rows.items())

    def add_index(self, x):
        if x.unique:
            for rowid, row in self.items():
                k = x.key(row)
                if k in x.map and all(row[c] is not None for c in x.cols):
                    raise IntegrityError("UNIQUE constraint failed: " + ", ".join(f"{self.name}.{self.cols[c].name}" for c in x.cols))
                x.map[k] = rowid
        self.indexes.append(x)


class Parser:
    def __init__(self, sql, toks):
        self.sql, self.toks, self.i, self.n, self.names = sql, toks, 0, 0, {}

    def peek(self, k=0):
        return self.toks[self.i + k][1].upper() if self.i + k < len(self.toks) and self.toks[self.i + k][0] in ("id", "op") else None

    def fail(self):
        if self.i >= len(self.toks):
            raise OperationalError("incomplete input")
        raise OperationalError(f'near "{self.toks[self.i][1]}": syntax error')

    def take(self, *words):
        """Consume the given keywords or operators if they come next."""
        if all(self.peek(k) == w for k, w in enumerate(words)):
            self.i += len(words)
            return True
        return False

    def need(self, *words):
        if not self.take(*words):
            self.fail()

    def name(self):
        if self.i < len(self.toks):
            kind, t, _, _ = self.toks[self.i]
            if kind == "id" and t.upper() not in _RESERVED:
                self.i += 1
                return t
            if kind == "qid":
                self.i += 1
                return t[1:-1].replace('""', '"') if t[0] == '"' else t[1:-1]
        self.fail()

    def commas(self, f):
        out = [f()]
        while self.take(","):
            out.append(f())
        return out

    def parens(self, f):
        self.need("(")
        r = self.commas(f)
        self.need(")")
        return r

    # ---- expressions
    def expr(self):
        a = self.conj()
        while self.take("OR"):
            a = ("or", a, self.conj())
        return a

    def conj(self):
        a = self.neg()
        while self.take("AND"):
            a = ("and", a, self.neg())
        return a

    def neg(self):
        return ("not", self.neg()) if self.take("NOT") else self.eq()

    def eq(self):
        a = self.rel()
        while True:
            t = self.peek()
            if t in ("=", "==", "!=", "<>"):
                self.i += 1
                a = ("cmp", "=" if t in ("=", "==") else "!=", a, self.rel())
            elif t == "IS":
                self.i += 1
                no = self.take("NOT")
                self.take("DISTINCT", "FROM")
                a = ("is", no, a, self.rel())
            elif t == "ISNULL" or t == "NOTNULL":
                self.i += 1
                a = ("is", t == "NOTNULL", a, ("lit", None))
            elif t in ("IN", "LIKE", "BETWEEN") or t == "NOT" and self.peek(1) in ("IN", "LIKE", "BETWEEN"):
                no = self.take("NOT")
                if self.take("BETWEEN"):
                    lo = self.rel()
                    self.need("AND")
                    r = ("and", ("cmp", ">=", a, lo), ("cmp", "<=", a, self.rel()))
                elif self.take("LIKE"):
                    r = ("like", a, self.rel())
                else:
                    self.need("IN")
                    self.need("(")
                    if self.peek() == "SELECT":
                        self.i += 1
                        r = ("insel", a, self.select())
                    else:
                        r = ("in", a, [] if self.peek() == ")" else self.commas(self.expr))
                    self.need(")")
                a = ("not", r) if no else r
            else:
                return a

    def _chain(self, ops, sub):
        a = sub()
        while self.peek() in ops:
            op = self.peek()
            self.i += 1
            a = ("cmp" if op in ("<", ">", "<=", ">=") else "bin", op, a, sub())
        return a

    def rel(self): return self._chain(("<", ">", "<=", ">="), self.bits)
    def bits(self): return self._chain(("&", "|", "<<", ">>"), self.sum)
    def sum(self): return self._chain(("+", "-"), self.mul)
    def mul(self): return self._chain(("*", "/", "%"), self.cat)
    def cat(self): return self._chain(("||",), self.unary)

    def unary(self):
        if self.take("-"):
            return ("bin", "-", ("lit", 0), self.unary())
        if self.take("+"):
            return self.unary()
        if self.take("~"):
            return ("inv", self.unary())
        return self.atom()

    def atom(self):
        if self.i >= len(self.toks):
            self.fail()
        kind, t, _, _ = self.toks[self.i]
        self.i += 1
        if kind == "str":
            return ("lit", t[1:-1].replace("''", "'"))
        if kind == "blob":
            return ("lit", bytes.fromhex(t[2:-1]))
        if kind == "num":
            v = int(t, 16) if t[:2] in ("0x", "0X") else number(t)
            return ("lit", v)
        if kind == "par":
            if t[0] != "?":
                n = self.names.get(t)
                if n is None:
                    self.n += 1
                    n = self.names[t] = self.n
            elif len(t) > 1:
                n = int(t[1:])
                self.n = max(self.n, n)
            else:
                self.n += 1
                n = self.n
            return ("par", n)
        if t == "(":
            if self.take("SELECT"):
                r = ("sub", self.select())
            else:
                r = self.expr()
            self.need(")")
            return r
        up = t.upper()
        if kind == "id":
            if up == "NULL":
                return ("lit", None)
            if up in ("TRUE", "FALSE"):
                return ("lit", int(up == "TRUE"))
            if up == "CASE":
                base = None if self.peek() == "WHEN" else self.expr()
                arms = []
                while self.take("WHEN"):
                    c = self.expr()
                    self.need("THEN")
                    arms.append((c if base is None else ("cmp", "=", base, c), self.expr()))
                other = self.expr() if self.take("ELSE") else ("lit", None)
                self.need("END")
                return ("case", arms, other)
            if up == "CAST":
                self.need("(")
                e = self.expr()
                self.need("AS")
                ty = self.type()
                self.need(")")
                return ("cast", e, affinity(ty))
            if up == "EXISTS":
                self.need("(")
                self.need("SELECT")
                r = ("exists", self.select())
                self.need(")")
                return r
            if self.peek() == "(":
                self.i += 1
                if self.take("*"):
                    self.need(")")
                    return ("call", t.lower(), None, False)
                distinct = self.take("DISTINCT")
                args = [] if self.peek() == ")" else self.commas(self.expr)
                self.need(")")
                return ("call", t.lower(), args, distinct)
        self.i -= 1
        n = self.name()
        if self.take("."):
            return ("col", n, self.name())
        return ("col", None, n)

    # ---- statements
    def type(self):
        out = []
        while self.i < len(self.toks) and self.toks[self.i][0] == "id" and self.peek() not in _RESERVED | {"AUTOINCREMENT", "COLLATE", "GENERATED"}:
            out.append(self.toks[self.i][1])
            self.i += 1
        if out and self.take("("):
            while not self.take(")"):
                if self.i >= len(self.toks):
                    self.fail()
                self.i += 1
        return " ".join(out)

    def select(self):
        if self.take("DISTINCT"):
            distinct = True
        else:
            self.take("ALL")
            distinct = False
        cols = self.commas(self.result_column)
        q = {"cols": cols, "distinct": distinct, "table": None, "alias": None, "where": None, "group": None, "having": None, "order": [], "limit": None, "offset": None}
        if self.take("FROM"):
            if self.peek() == "(":
                raise NotSupportedError("LeanPython's sqlite3 does not support subqueries in FROM")
            q["table"] = self.name()
            if self.take("AS") or self.i < len(self.toks) and self.toks[self.i][0] == "id" and self.peek() not in _RESERVED | {
                    "LEFT", "INNER", "CROSS", "NATURAL", "RIGHT", "FULL", "OFFSET", "EXCEPT", "INTERSECT"}:
                q["alias"] = self.name()
        if self.take("WHERE"):
            q["where"] = self.expr()
        if self.take("GROUP", "BY"):
            q["group"] = self.commas(self.expr)
            if self.take("HAVING"):
                q["having"] = self.expr()
        if self.peek() in (",", "JOIN", "LEFT", "INNER", "CROSS", "NATURAL", "RIGHT", "FULL", "UNION", "EXCEPT", "INTERSECT"):
            raise NotSupportedError(f"LeanPython's sqlite3 does not support {'joins' if self.peek() not in ('UNION', 'EXCEPT', 'INTERSECT') else self.peek()}")
        if self.take("ORDER", "BY"):
            def term():
                e = self.expr()
                return e, self.take("DESC") or self.take("ASC") and False
            q["order"] = self.commas(term)
        if self.take("LIMIT"):
            q["limit"] = self.expr()
            if self.take("OFFSET"):
                q["offset"] = self.expr()
            elif self.take(","):
                q["offset"], q["limit"] = q["limit"], self.expr()
        return q

    def result_column(self):
        if self.take("*"):
            return "*", None
        start = self.i
        e = self.expr()
        named = self.take("AS")
        if named or self.i < len(self.toks) and self.toks[self.i][0] in ("id", "qid") and self.peek() not in _RESERVED:
            if self.toks[self.i][0] == "str":
                self.i += 1
                return e, self.toks[self.i - 1][1][1:-1]
            return e, self.name()
        return e, e[2] if e[0] == "col" else self.sql[self.toks[start][2]:self.toks[self.i - 1][3]]


def _like(s, pattern):
    rx = "".join(".*" if c == "%" else "." if c == "_" else re.escape(c) for c in pattern)
    return re.fullmatch(rx, s, re.S | re.I | re.A) is not None


class Env:
    """What an expression can refer to: the current row, or for aggregates the rows of the group."""

    def __init__(self, db, params, table=None, alias=None, outer=None):
        self.db, self.params, self.table, self.outer = db, params, table, outer
        self.names = {x.lower() for x in (alias or (table.name if table else None),) if x}
        self.rowid, self.row, self.group = None, None, None

    def column(self, q, name):
        """(table column index or None for the rowid, environment) of a column reference."""
        e = self
        while e is not None:
            if e.table is not None and (q is None or q.lower() in e.names):
                i = e.table.col(name)
                if i >= 0:
                    return i, e
                if name.lower() in ("rowid", "_rowid_", "oid"):
                    return None, e
            e = e.outer
        raise OperationalError(f"no such column: {q + '.' if q else ''}{name}")

    def affinity(self, e):
        if e[0] == "col":
            i, env = self.column(e[1], e[2])
            return "INTEGER" if i is None else env.table.cols[i].affinity
        return e[2] if e[0] == "cast" else None

    def eval(self, e):
        k = e[0]
        if k == "lit":
            return e[1]
        if k == "par":
            return self.params[e[1] - 1]
        if k == "col":
            i, env = self.column(e[1], e[2])
            if env.row is None:
                return None
            return env.rowid if i is None else env.row[i]
        if k == "cmp":
            return self.compare(e[1], e[2], e[3])
        if k == "and" or k == "or":
            a = true(self.eval(e[1]))
            if a is (k == "or"):
                return int(a)
            b = true(self.eval(e[2]))
            return int(b) if b is (k == "or") else None if a is None or b is None else int(b)
        if k == "not":
            a = true(self.eval(e[1]))
            return None if a is None else int(not a)
        if k == "is":
            return int((key(self.eval(e[2])) == key(self.eval(e[3]))) != e[1])
        if k == "in" or k == "insel":
            a = self.eval(e[1])
            vs = [self.eval(x) for x in e[2]] if k == "in" else [r[0] for r in self.db.select(e[2], self.params, self)[1]]
            aff = self.affinity(e[1])
            if aff:
                vs = [coerce(v, aff) if aff != "BLOB" else v for v in vs]
            if not vs:
                return 0
            if a is None:
                return None
            return 1 if key(a) in [key(v) for v in vs] else None if None in vs else 0
        if k == "like":
            a, b = text(self.eval(e[1])), text(self.eval(e[2]))
            return None if a is None or b is None else int(_like(a, b))
        if k == "bin":
            return self.binary(e[1], self.eval(e[2]), self.eval(e[3]))
        if k == "inv":
            a = arith(self.eval(e[1]))
            return None if a is None else ~int(a)
        if k == "case":
            for c, v in e[1]:
                if true(self.eval(c)):
                    return self.eval(v)
            return self.eval(e[2])
        if k == "cast":
            v = self.eval(e[1])
            if v is None:
                return None
            if e[2] == "TEXT":
                return text(v)
            if e[2] == "BLOB":
                return v if type(v) is bytes else text(v).encode()
            v = arith(v)
            return int(v) if e[2] == "INTEGER" else float(v) if e[2] == "REAL" else coerce(v, e[2])
        if k == "sub":
            rows = self.db.select(e[1], self.params, self)[1]
            return rows[0][0] if rows else None
        if k == "exists":
            return int(bool(self.db.select(e[1], self.params, self)[1]))
        return self.call(e[1], e[2], e[3])

    def compare(self, op, x, y):
        a, b = self.eval(x), self.eval(y)
        if a is None or b is None:
            return None
        if type(a) is not type(b):
            p, q = self.affinity(x), self.affinity(y)
            num = ("INTEGER", "REAL", "NUMERIC")
            if p in num and q not in num:
                b = coerce(b, "NUMERIC")
            elif q in num and p not in num:
                a = coerce(a, "NUMERIC")
            elif p == "TEXT" and q is None:
                b = coerce(b, "TEXT")
            elif q == "TEXT" and p is None:
                a = coerce(a, "TEXT")
        a, b = key(a), key(b)
        return int(a == b if op == "=" else a != b if op == "!=" else a < b if op == "<" else a > b if op == ">" else a <= b if op == "<=" else a >= b)

    def binary(self, op, a, b):
        if op == "||":
            a, b = text(a), text(b)
            return None if a is None or b is None else a + b
        a, b = arith(a), arith(b)
        if a is None or b is None:
            return None
        if op in ("&", "|", "<<", ">>"):
            a, b = int(a), int(b)
            return a & b if op == "&" else a | b if op == "|" else a << b if op == "<<" else a >> b
        if op in "/%":
            if op == "%":
                a, b = int(a), int(b)
            if b == 0:
                return None
            if type(a) is int and type(b) is int:
                q = abs(a) // abs(b) * (1 if (a < 0) == (b < 0) else -1)
                return q if op == "/" else a - q * b
            return a / b
        r = a + b if op == "+" else a - b if op == "-" else a * b
        return float(r) if type(r) is int and not -(1 << 63) <= r < 1 << 63 else r

    def call(self, name, args, distinct):
        if name in _AGG and (args is None or len(args) == 1 or name == "group_concat"):
            return self.aggregate(name, args, distinct)
        vs = [self.eval(a) for a in args or []]
        n = len(vs)
        if name in self.db.functions:
            return self.db.functions[name](*vs)
        if name in ("coalesce", "ifnull"):
            return next((v for v in vs if v is not None), None)
        if name == "nullif" and n == 2:
            return None if key(vs[0]) == key(vs[1]) else vs[0]
        if name == "typeof" and n == 1:
            return {type(None): "null", int: "integer", float: "real", str: "text", bytes: "blob"}[type(vs[0])]
        if name == "random" and n == 0:
            return random.getrandbits(64) - (1 << 63)
        if name == "last_insert_rowid" and n == 0:
            return self.db.lastrowid or 0
        if name == "sqlite_version" and n == 0:
            return "0.0.0"
        if name in ("max", "min") and n > 1:
            return None if None in vs else (max if name == "max" else min)(vs, key=key)
        if name == "hex" and n == 1:
            return (vs[0] if type(vs[0]) is bytes else (text(vs[0]) or "").encode()).hex().upper()
        if name in ("length", "upper", "lower", "abs", "round", "substr", "substring", "trim", "ltrim", "rtrim", "replace", "instr") and n:
            if vs[0] is None:
                return None
            v = vs[0]
            if name == "length":
                return len(v if type(v) is bytes else text(v))
            if name == "abs":
                return abs(arith(v))
            if name == "round":
                k = int(vs[1]) if n > 1 else 0
                x = arith(v)
                return float(f"{abs(x) + 10.0 ** -(k + 13):.{k}f}") * (1 if x >= 0 else -1)
            if name in ("substr", "substring"):
                v = v if type(v) is bytes else text(v)
                start, size = int(vs[1]), int(vs[2]) if n > 2 else 1 << 62
                start = start - 1 if start > 0 else max(len(v) + start, 0) if start < 0 else 0
                return v[start:start + size] if size >= 0 else v[max(start + size, 0):start]
            if name == "upper" or name == "lower":
                return "".join(c.upper() if c.isascii() else c for c in text(v)) if name == "upper" else "".join(c.lower() if c.isascii() else c for c in text(v))
            if name == "replace" and n == 3:
                return text(v).replace(text(vs[1]), text(vs[2])) if vs[1] else text(v)
            if name == "instr" and n == 2:
                return text(v).find(text(vs[1])) + 1
            chars = text(vs[1]) if n > 1 else " "
            return text(v).strip(chars) if name == "trim" else text(v).lstrip(chars) if name == "ltrim" else text(v).rstrip(chars)
        raise OperationalError(f"no such function: {name}")

    def aggregate(self, name, args, distinct):
        if self.group is None:
            raise OperationalError(f"misuse of aggregate function {name.upper()}()")
        if args is None:
            return len(self.group)
        saved, rows = (self.rowid, self.row, self.group), self.group
        self.group = None
        vs = []
        for self.rowid, self.row in rows:
            v = self.eval(args[0])
            if v is not None:
                vs.append(v)
        sep = text(self.eval(args[1])) if len(args) > 1 else ","
        self.rowid, self.row, self.group = saved
        if distinct:
            vs = list({key(v): v for v in vs}.values())
        if name == "count":
            return len(vs)
        if name == "total":
            return float(sum(map(arith, vs)))
        if not vs:
            return None
        if name in ("max", "min"):
            return (max if name == "max" else min)(vs, key=key)
        if name == "group_concat":
            return sep.join(map(text, vs))
        if name == "avg":
            return float(sum(map(arith, vs))) / len(vs)
        # what is no number counts for 0.0
        total = sum(map(arith, vs))
        return total if all(type(v) is int or type(v) is str and type(number(v)) is int for v in vs) else float(total)


def has_aggregate(e):
    if isinstance(e, tuple) and e:
        if e[0] == "call" and e[1] in _AGG and (e[2] is None or len(e[2]) == 1 or e[1] == "group_concat"):
            return True
        return e[0] not in ("sub", "exists", "lit") and any(has_aggregate(x) for x in e[1:])
    return isinstance(e, list) and any(has_aggregate(x) for x in e)


class Database:
    """Tables held in memory, with the file rewritten when a transaction commits. There is no locking between processes."""

    def __init__(self, path):
        self.path = None if path in (":memory:", "") else path
        self.tables, self.functions = {}, {}
        self.user_version = self.counter = self.cookie = 0
        self.undo, self.dirty, self.lastrowid, self.changes, self.stamp = None, False, None, 0, None
        if self.path is not None:
            if os.path.isdir(path) or not os.path.isdir(os.path.dirname(path) or "."):
                raise OperationalError("unable to open database file")
            if not os.path.exists(path):
                open(path, "wb").close()
            self.load()

    # ---- file
    def _stamp(self):
        s = os.stat(self.path)
        return s.st_mtime, s.st_size

    def refresh(self):
        if self.path is not None and self.undo is None and os.path.exists(self.path) and self._stamp() != self.stamp:
            self.load()

    def load(self):
        self.stamp = self._stamp()
        self.tables = {}
        with open(self.path, "rb") as f:
            data = f.read()
        if not data:
            return
        if os.path.exists(self.path + "-wal") and os.path.getsize(self.path + "-wal"):
            raise NotSupportedError("LeanPython's sqlite3 does not read write-ahead logs")
        try:
            r = _file.Reader(data)
            schema = [v for _, v in r.table(1)]
        except ValueError as e:
            raise DatabaseError(str(e)) from None
        self.user_version, self.counter, self.cookie = r.user_version, r.counter, r.cookie
        for kind, name, tbl, root, sql in schema:
            if kind not in ("table", "index"):
                raise NotSupportedError(f"LeanPython's sqlite3 does not support the {kind} {name}")
            if kind == "table":
                self.create(Parser(sql, tokenize(sql)), sql)
                t = self.tables[name.lower()]
                for rowid, row in r.table(root):
                    row += [None if c.default is None else c.default for c in t.cols[len(row):]]
                    if t.pk is not None:
                        row[t.pk] = rowid
                    t.put(rowid, [float(v) if c.affinity == "REAL" and type(v) is int else v for v, c in zip(row, t.cols)])
        for kind, name, tbl, root, sql in schema:
            if kind == "index" and sql:
                self.create(Parser(sql, tokenize(sql)), sql)
        self.undo, self.dirty = None, False

    def save(self):
        w = _file.Writer()
        schema = []
        for t in self.tables.values():
            rows = t.items()
            if t.pk is not None:
                rows = [(i, [None if k == t.pk else v for k, v in enumerate(r)]) for i, r in rows]
            schema.append(["table", t.name, t.name, w.table(rows), t.sql])
            for x in t.indexes:
                entries = sorted((x.key(r), i) for i, r in t.items())
                schema.append(["index", x.name, t.name, w.index([[t.rows[i][c] for c in x.cols] + [i] for _, i in entries]), x.sql])
        w.table([(i + 1, r) for i, r in enumerate(schema)], first=True)
        self.counter += 1
        data = w.finish(self.user_version, self.counter, self.cookie)
        tmp = self.path + "-tmp"
        with open(tmp, "wb") as f:
            f.write(data)
        os.replace(tmp, self.path)
        self.stamp = self._stamp()

    # ---- transactions
    def begin(self):
        if self.undo is not None:
            raise OperationalError("cannot start a transaction within a transaction")
        self.refresh()
        self.undo, self.dirty = [], False

    def commit(self):
        if self.undo is not None:
            if self.dirty and self.path is not None:
                self.save()
            self.undo, self.dirty = None, False

    def back(self, mark=0):
        while len(self.undo) > mark:
            t, rowid, old = self.undo.pop()
            if t is None:
                self.tables = rowid
                for x, ixs in zip(self.tables.values(), old):
                    x.indexes = ixs
            else:
                if rowid in t.rows:
                    t.drop(rowid)
                if old is not None:
                    t.put(rowid, old)

    def rollback(self):
        if self.undo is not None:
            self.back()
            self.undo, self.dirty = None, False

    def _put(self, t, rowid, row):
        self.undo.append((t, rowid, t.rows.get(rowid)))
        if rowid in t.rows:
            t.drop(rowid)
        t.put(rowid, row)

    def _drop(self, t, rowid):
        self.undo.append((t, rowid, t.drop(rowid)))

    def _schema(self):
        self.undo.append((None, dict(self.tables), [list(t.indexes) for t in self.tables.values()]))
        self.cookie += 1

    # ---- statements
    def table(self, name):
        t = self.tables.get(name.lower())
        if t is None:
            if name.lower() in ("sqlite_master", "sqlite_schema"):
                t = Table(name, [Column(n, "TEXT") for n in ("type", "name", "tbl_name")] + [Column("rootpage", "INT"), Column("sql", "TEXT")], None)
                for x in self.tables.values():
                    t.put(t.last + 1, ["table", x.name, x.name, 0, x.sql])
                    for i in x.indexes:
                        t.put(t.last + 1, ["index", i.name, x.name, 0, i.sql])
                return t
            raise OperationalError(f"no such table: {name}")
        return t

    def run(self, sql, toks, bind, autocommit):
        """Execute one statement; returns (column names or None, rows, number of changed rows or -1)."""
        p = Parser(sql, toks)
        word = p.peek()
        if word in ("BEGIN", "COMMIT", "END", "ROLLBACK", "SAVEPOINT", "RELEASE"):
            if len(toks) > 1 and p.peek(1) not in ("TRANSACTION", "DEFERRED", "IMMEDIATE", "EXCLUSIVE"):
                raise NotSupportedError("LeanPython's sqlite3 does not support savepoints")
            if word == "BEGIN":
                self.begin()
            elif self.undo is None:
                raise OperationalError(f"cannot {'rollback' if word == 'ROLLBACK' else 'commit'} - no transaction is active")
            else:
                (self.rollback if word == "ROLLBACK" else self.commit)()
            return None, [], -1
        if word == "PRAGMA":
            return self.pragma(p)
        if word == "VACUUM" or word == "ANALYZE":
            return None, [], -1
        if word not in ("SELECT", "INSERT", "REPLACE", "UPDATE", "DELETE", "CREATE", "DROP", "ALTER"):
            if word in ("WITH", "VALUES", "EXPLAIN", "ATTACH", "DETACH", "REINDEX"):
                raise NotSupportedError(f"LeanPython's sqlite3 does not support {word}")
            p.fail()
        self.refresh()
        if word == "SELECT":
            p.i += 1
            q = p.select()
            self.done(p)
            names, rows = self.select(q, bind(p))
            return names, rows, -1
        own = self.undo is None
        if own:
            self.begin()
        mark = len(self.undo)
        try:
            if word in ("CREATE", "DROP", "ALTER"):
                n = self.create(p, sql[toks[0][2]:toks[-1][3]]) if word == "CREATE" else self.alter(p)
                r = None, [], -1
            else:
                r = None, [], self.write(p, word, bind)
                self.changes += r[2]
        except BaseException:
            self.back(mark)
            if own:
                self.undo = None
            raise
        if len(self.undo) > mark:
            self.dirty = True
        if own and autocommit:
            self.commit()
        return r

    def done(self, p):
        if p.i < len(p.toks):
            p.fail()

    def pragma(self, p):
        p.need("PRAGMA")
        n = p.name().lower()
        v = None
        if p.take("=") or p.take("("):
            neg = p.take("-")
            v = p.toks[p.i][1] if p.i < len(p.toks) else p.fail()
            v = "-" + v if neg else v.strip("'\"")
        if n == "user_version":
            if v is None:
                return ["user_version"], [(self.user_version,)], -1
            self.user_version = int(v)
            if self.path is not None and self.undo is None:
                self.save()
            else:
                self.dirty = True
            return None, [], -1
        if n == "table_info":
            t = self.tables.get(v.lower())
            rows = [] if t is None else [(i, c.name, c.type, int(c.notnull), None if c.default is None else repr(c.default), int(i == t.pk)) for i, c in enumerate(t.cols)]
            return ["cid", "name", "type", "notnull", "dflt_value", "pk"], rows, -1
        if n == "integrity_check":
            return [n], [("ok",)], -1
        if n == "journal_mode":
            return [n], [("memory" if self.path is None else "delete",)], -1
        if n in ("synchronous", "foreign_keys", "cache_size", "temp_store", "mmap_size", "busy_timeout"):
            return (None, [], -1) if v is not None else ([n], [(0,)], -1)
        raise NotSupportedError(f"LeanPython's sqlite3 does not support PRAGMA {n}")

    def create(self, p, sql):
        p.need("CREATE")
        if p.peek() in ("TEMP", "TEMPORARY", "VIEW", "TRIGGER", "VIRTUAL"):
            raise NotSupportedError(f"LeanPython's sqlite3 does not support CREATE {p.peek()}")
        unique = p.take("UNIQUE")
        if not p.take("INDEX"):
            p.need("TABLE")
        else:
            maybe = p.take("IF", "NOT", "EXISTS")
            name = p.name()
            p.need("ON")
            t = self.table(p.name())

            def column():
                c = p.name()
                p.take("ASC")
                if t.col(c) < 0:
                    raise OperationalError(f"no such column: {c}")
                return t.col(c)
            cols = p.parens(column)
            if p.i < len(p.toks):
                raise NotSupportedError("LeanPython's sqlite3 supports plain ascending column indexes only")
            if any(x.name.lower() == name.lower() for u in self.tables.values() for x in u.indexes):
                if maybe:
                    return
                raise OperationalError(f"index {name} already exists")
            if self.undo is not None:
                self._schema()
            t.add_index(Index(name, t, cols, unique, re.sub(r"(?i)\bIF\s+NOT\s+EXISTS\s+", "", sql, count=1)))
            return
        maybe = p.take("IF", "NOT", "EXISTS")
        name = p.name()
        if name.lower() in self.tables:
            if maybe:
                return
            raise OperationalError(f"table {name} already exists")
        if name.lower().startswith("sqlite_"):
            raise OperationalError(f"object name reserved for internal use: {name}")
        t = Table(name, [], re.sub(r"(?i)\bIF\s+NOT\s+EXISTS\s+", "", sql, count=1))
        uniques = []

        def refs():
            p.name()
            if p.peek() == "(":
                p.parens(p.name)
            while p.take("ON"):
                if not (p.take("DELETE") or p.take("UPDATE")):
                    p.fail()
                if not (p.take("SET", "NULL") or p.take("SET", "DEFAULT") or p.take("NO", "ACTION")):
                    p.i += 1

        def index_of(n):
            i = t.col(n)
            if i < 0:
                raise OperationalError(f'table {name} has no column named {n}')
            return i

        def item():
            if p.peek() in ("PRIMARY", "UNIQUE", "CHECK", "FOREIGN", "CONSTRAINT"):
                if p.take("CONSTRAINT"):
                    p.name()
                if p.take("PRIMARY", "KEY"):
                    cs = [index_of(c) for c in p.parens(p.name)]
                    if len(cs) == 1 and t.cols[cs[0]].type.upper() == "INTEGER":
                        t.pk = cs[0]
                    else:
                        uniques.append(cs)
                elif p.take("UNIQUE"):
                    uniques.append([index_of(c) for c in p.parens(p.name)])
                elif p.take("CHECK"):
                    check()
                else:
                    p.need("FOREIGN", "KEY")
                    p.parens(p.name)
                    p.need("REFERENCES")
                    refs()
                return
            n = p.name()
            if t.col(n) >= 0:
                raise OperationalError(f"duplicate column name: {n}")
            c = Column(n, p.type())
            t.cols.append(c)
            i = len(t.cols) - 1
            while p.peek() not in (",", ")", None):
                if p.take("CONSTRAINT"):
                    p.name()
                elif p.take("PRIMARY", "KEY"):
                    p.take("ASC")
                    if p.peek() == "AUTOINCREMENT":
                        raise NotSupportedError("LeanPython's sqlite3 does not support AUTOINCREMENT")
                    if c.type.upper() == "INTEGER":
                        t.pk = i
                    else:
                        uniques.append([i])
                elif p.take("NOT", "NULL"):
                    c.notnull = True
                elif p.take("NULL"):
                    pass
                elif p.take("UNIQUE"):
                    uniques.append([i])
                elif p.take("CHECK"):
                    check()
                elif p.take("DEFAULT"):
                    c.default = coerce(Env(self, ()).eval(p.unary()), c.affinity)
                elif p.take("REFERENCES"):
                    refs()
                else:
                    if p.peek() in ("COLLATE", "GENERATED", "AS"):
                        raise NotSupportedError(f"LeanPython's sqlite3 does not support {p.peek()} columns")
                    p.fail()

        def check():
            p.need("(")
            a = p.i
            e = p.expr()
            t.checks.append((e, p.sql[p.toks[a][2]:p.toks[p.i - 1][3]]))
            p.need(")")
        p.parens(item)
        if p.i < len(p.toks):
            if p.peek() in ("WITHOUT", "STRICT"):
                raise NotSupportedError(f"LeanPython's sqlite3 does not support {p.peek()} tables")
            p.fail()
        for k, cs in enumerate(uniques):
            t.indexes.append(Index(f"sqlite_autoindex_{name}_{k + 1}", t, cs, True, None))
        if self.undo is not None:
            self._schema()
        self.tables[name.lower()] = t

    def alter(self, p):
        if p.take("ALTER"):
            raise NotSupportedError("LeanPython's sqlite3 does not support ALTER TABLE")
        p.need("DROP")
        index = p.take("INDEX")
        if not index:
            p.need("TABLE")
        maybe = p.take("IF", "EXISTS")
        n = p.name()
        self.done(p)
        if index:
            for t in self.tables.values():
                for x in t.indexes:
                    if x.name.lower() == n.lower():
                        if x.sql is None:
                            raise OperationalError("index associated with UNIQUE or PRIMARY KEY constraint cannot be dropped")
                        self._schema()
                        t.indexes = [y for y in t.indexes if y is not x]
                        return
        elif n.lower() in self.tables:
            self._schema()
            self.tables = {k: t for k, t in self.tables.items() if k != n.lower()}
            return
        if not maybe:
            raise OperationalError(f"no such {'index' if index else 'table'}: {n}")

    def scan(self, env, where):
        """Rows satisfying `where`, using a key lookup when the condition is an equality on a unique column."""
        t = env.table
        if where is not None:
            todo, items = [where], None
            while todo and items is None:
                e = todo.pop()
                if e[0] == "and":
                    todo += [e[2], e[1]]
                elif e[0] == "cmp" and e[1] == "=":
                    for c, v in ((e[2], e[3]), (e[3], e[2])):
                        if c[0] == "col" and v[0] in ("par", "lit"):
                            i, owner = env.column(c[1], c[2])
                            if owner is not env:
                                continue
                            v = env.eval(v)
                            if v is None:
                                return []
                            v = coerce(v, "INTEGER" if i is None else t.cols[i].affinity)
                            if i is None or i == t.pk:
                                items = [(v, t.rows[v])] if type(v) in (int, float) and v in t.rows else []
                            else:
                                x = next((x for x in t.indexes if x.unique and x.cols == [i]), None)
                                if x is not None:
                                    r = x.map.get((key(v),))
                                    items = [] if r is None else [(r, t.rows[r])]
                            break
            out = []
            for env.rowid, env.row in t.items() if items is None else items:
                if true(env.eval(where)):
                    out.append((env.rowid, env.row))
            return out
        return t.items()

    def select(self, q, params, outer=None):
        t = None if q["table"] is None else self.table(q["table"])
        env = Env(self, params, t, q["alias"], outer)
        cols, names = [], []
        for e, n in q["cols"]:
            if e == "*":
                if t is None:
                    raise OperationalError("no tables specified")
                cols += [("col", None, c.name) for c in t.cols]
                names += [c.name for c in t.cols]
            else:
                cols.append(e)
                names.append(t.cols[env.column(e[1], e[2])[0]].name if e[0] == "col" and n == e[2] and t and t.col(n) >= 0 else n)
        where, having = (self._names(q[k], names, cols, env) for k in ("where", "having"))
        found = self.scan(env, where) if t is not None else [(None, None)] if where is None or true(env.eval(where)) else []
        grouped = q["group"] is not None or any(has_aggregate(e) for e in cols)
        if grouped:
            if q["group"] is None:
                groups = [found]
            else:
                by = {}
                for env.rowid, env.row in found:
                    by.setdefault(tuple(key(env.eval(self._alias(g, names, cols, env))) for g in q["group"]), []).append((env.rowid, env.row))
                groups = [by[k] for k in sorted(by)]
        else:
            groups = [[r] for r in found]
            if not found:
                for e in cols:  # report unknown columns even when no row matches
                    self._check(env, e)
        out = []
        for g in groups:
            env.rowid, env.row = g[0] if g else (None, None)
            env.group = g if grouped else None
            if having is not None and not true(env.eval(having)):
                continue
            row = tuple(env.eval(e) for e in cols)
            ks = []
            for e, desc in q["order"]:
                if e[0] == "lit" and type(e[1]) is int:
                    v = row[e[1] - 1]
                else:
                    e = self._alias(e, names, cols, env)
                    v = env.eval(e)
                ks.append(key(v))
            out.append((ks, row))
        env.group = None
        if q["distinct"]:
            out = list({tuple(map(key, r)): (k, r) for k, r in reversed(out)}.values())[::-1]
        for i in reversed(range(len(q["order"]))):
            out.sort(key=lambda kr: kr[0][i], reverse=bool(q["order"][i][1]))
        rows = [r for _, r in out]
        skip = arith(env.eval(q["offset"])) if q["offset"] is not None else 0
        if skip and skip > 0:
            rows = rows[skip:]
        if q["limit"] is not None:
            n = env.eval(q["limit"])
            if type(n) is not int:
                raise IntegrityError("datatype mismatch")
            if n >= 0:
                rows = rows[:n]
        return names, rows

    def _alias(self, e, names, cols, env):
        if e[0] == "col" and e[1] is None and (env.table is None or env.table.col(e[2]) < 0) and e[2] in names:
            return cols[names.index(e[2])]
        return e

    def _names(self, e, names, cols, env):
        """`e` with references to result column names replaced by their expressions."""
        if isinstance(e, list):
            return [self._names(x, names, cols, env) for x in e]
        if not isinstance(e, tuple) or not e or e[0] in ("lit", "par"):
            return e
        if e[0] == "col":
            return self._alias(e, names, cols, env)
        return tuple(self._names(x, names, cols, env) if isinstance(x, (tuple, list)) else x for x in e)

    def _check(self, env, e):
        if isinstance(e, tuple) and e and e[0] == "col":
            env.column(e[1], e[2])
        elif isinstance(e, tuple) and e and e[0] not in ("lit", "sub", "exists", "insel"):
            for x in e[1:]:
                for y in x if isinstance(x, list) else [x]:
                    self._check(env, y)

    def store(self, t, row, rowid, old, conflict):
        """Check constraints and store a row. `old` is the rowid being updated, if any. Returns False if ignored."""
        for i, c in enumerate(t.cols):
            if row[i] is None and c.notnull and i != t.pk:
                if conflict == "REPLACE" and c.default is not None:
                    row[i] = c.default
                    continue
                if conflict == "IGNORE":
                    return False
                raise IntegrityError(f"NOT NULL constraint failed: {t.name}.{c.name}")
        env = Env(self, (), t)
        env.rowid, env.row = rowid, row
        for e, src in t.checks:
            if true(env.eval(e)) is False:
                if conflict == "IGNORE":
                    return False
                raise IntegrityError(f"CHECK constraint failed: {src}")
        clashes = []
        if rowid in t.rows and rowid != old:
            clashes.append((rowid, t.cols[t.pk].name if t.pk is not None else "rowid"))
        for x in t.indexes:
            if x.unique and all(row[c] is not None for c in x.cols):
                r = x.map.get(x.key(row))
                if r is not None and r != old:
                    clashes.append((r, f", {t.name}.".join(t.cols[c].name for c in x.cols)))
        if clashes:
            if conflict == "IGNORE":
                return False
            if conflict != "REPLACE":
                raise IntegrityError(f"UNIQUE constraint failed: {t.name}.{clashes[0][1]}")
            for r in {r for r, _ in clashes}:
                self._drop(t, r)
        if old is not None and old != rowid:
            self._drop(t, old)
        self._put(t, rowid, row)
        return True

    def write(self, p, word, bind):
        p.i += 1
        conflict = "REPLACE" if word == "REPLACE" else None
        if word in ("INSERT", "UPDATE") and p.take("OR"):
            conflict = p.peek()
            p.i += 1
            if conflict not in ("REPLACE", "IGNORE", "ABORT"):
                raise NotSupportedError(f"LeanPython's sqlite3 does not support OR {conflict}")
        n = 0
        if word == "DELETE":
            p.need("FROM")
            t = self.table(p.name())
            where = p.expr() if p.take("WHERE") else None
            self.done(p)
            for rowid, _ in self.scan(Env(self, bind(p), t), where):
                self._drop(t, rowid)
                n += 1
            return n
        if word == "UPDATE":
            t = self.table(p.name())
            p.need("SET")

            def one():
                c = p.name()
                p.need("=")
                if t.col(c) < 0:
                    raise OperationalError(f"no such column: {c}")
                return t.col(c), p.expr()
            sets = p.commas(one)
            where = p.expr() if p.take("WHERE") else None
            self.done(p)
            env = Env(self, bind(p), t)
            for rowid, row in self.scan(env, where):
                env.rowid, env.row = rowid, row
                new = list(row)
                for c, e in sets:
                    new[c] = coerce(env.eval(e), t.cols[c].affinity)
                target = rowid if t.pk is None else self.rowid(new[t.pk])
                n += self.store(t, new, target, rowid, conflict)
            return n
        p.need("INTO")
        t = self.table(p.name())
        cols = list(range(len(t.cols)))
        if p.peek() == "(":
            cols = []
            for c in p.parens(p.name):
                if t.col(c) < 0:
                    raise OperationalError(f"table {t.name} has no column named {c}")
                cols.append(t.col(c))
        source = None
        if p.take("DEFAULT", "VALUES"):
            cols, tuples = [], [[]]
        elif p.take("SELECT"):
            source = p.select()
        else:
            p.need("VALUES")
            tuples = p.commas(lambda: p.parens(p.expr))
        if p.peek() in ("ON", "RETURNING"):
            raise NotSupportedError(f"LeanPython's sqlite3 does not support {'ON CONFLICT' if p.peek() == 'ON' else 'RETURNING'}")
        self.done(p)
        params = bind(p)
        env = Env(self, params)
        for tup in self.select(source, params)[1] if source else tuples:
            if len(tup) != len(cols):
                raise OperationalError(f"table {t.name} has {len(cols)} columns but {len(tup)} values were supplied" if len(cols) == len(t.cols)
                                       else f"{len(tup)} values for {len(cols)} columns")
            row = [c.default for c in t.cols]
            for c, e in zip(cols, tup):
                row[c] = coerce(e if source else env.eval(e), t.cols[c].affinity)
            rowid = t.last + 1 if t.pk is None or row[t.pk] is None else self.rowid(row[t.pk])
            if t.pk is not None:
                row[t.pk] = rowid
            if self.store(t, row, rowid, None, conflict):
                self.lastrowid = rowid
                n += 1
        return n

    @staticmethod
    def rowid(v):
        if type(v) is not int:
            raise IntegrityError("datatype mismatch")
        return v
