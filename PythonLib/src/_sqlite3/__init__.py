"""A small SQL engine reading and writing real SQLite database files, for systems without the library of SQLite.

It is a replacement: programs find it only with `LEANPYTHON_REPLACEMENTS=1` in the environment. Its version is 0.0.0, which no SQLite has.

Statements work on one table at a time: CREATE/DROP TABLE and INDEX, INSERT, SELECT with aggregates, GROUP BY and ORDER BY, UPDATE and DELETE.
What is missing (joins, views, triggers, ALTER TABLE, ...) raises NotSupportedError. Files are not locked, so one process should use a database at a time.
"""
from _sqlite3._errors import (Warning, Error, InterfaceError, DatabaseError, OperationalError, IntegrityError, ProgrammingError, DataError, InternalError,
                             NotSupportedError)
from _sqlite3 import _sql

PARSE_DECLTYPES, PARSE_COLNAMES = 1, 2
threadsafety, sqlite_version, _deprecated_version = 1, "0.0.0", "2.6.0"
LEGACY_TRANSACTION_CONTROL = -1
adapters, converters = {}, {}


class PrepareProtocol:
    __module__ = "sqlite3"


def register_adapter(type, adapter, /): adapters[type, PrepareProtocol] = adapter


def register_converter(typename, converter, /): converters[typename.upper()] = converter


def adapt(obj, proto=PrepareProtocol, /, *alt):
    f = adapters.get((type(obj), proto))
    if f is not None:
        return f(obj)
    for f, a in ((getattr(proto, "__adapt__", None), obj), (getattr(obj, "__conform__", None), proto)):
        if f is not None:
            v = f(a)
            if v is not None:
                return v
    if alt:
        return alt[0]
    raise ProgrammingError("can't adapt")


def complete_statement(statement):
    """Does the text end with a complete statement?"""
    toks = _sql.split(statement) if statement.rstrip().endswith(";") else []
    return bool(toks)


def enable_callback_tracebacks(enable, /): pass


class Blob:
    __module__ = "sqlite3"

    def __new__(cls, *args): raise TypeError("cannot create 'sqlite3.Blob' instances")


class Row:
    __module__ = "sqlite3"
    __slots__ = ("_names", "_values")

    def __new__(cls, cursor, values):
        r = object.__new__(cls)
        r._names, r._values = [d[0] for d in cursor.description], tuple(values)
        return r

    def __init__(self, cursor, values): pass
    def keys(self): return list(self._names)
    def __len__(self): return len(self._values)
    def __iter__(self): return iter(self._values)

    def __getitem__(self, k):
        if isinstance(k, str):
            for n, v in zip(self._names, self._values):
                if n == k or n.lower() == k.lower():
                    return v
            raise IndexError("No item with that key")
        return self._values[k]

    def __eq__(self, o): return (self._names, self._values) == (o._names, o._values) if isinstance(o, Row) else NotImplemented
    def __hash__(self): return hash((tuple(self._names), self._values))


def _bind_one(v, name):
    if type(v) not in (int, float, str, bytes, bytearray) and v is not None:
        v = adapt(v, PrepareProtocol, v)
    if v is None or type(v) in (float, str, bytes):
        return v
    if isinstance(v, int):
        v = int(v)
        if not -(1 << 63) <= v < 1 << 63:
            raise OverflowError("Python int too large to convert to SQLite INTEGER")
        return v
    if isinstance(v, float):
        return float(v)
    if isinstance(v, str):
        return str.__str__(v)
    if isinstance(v, (bytes, bytearray, memoryview)):
        return bytes(v)
    raise ProgrammingError(f"Error binding parameter {name}: type '{type(v).__name__}' is not supported")


class Cursor:
    __module__ = "sqlite3"

    def __init__(self, connection):
        self.connection = connection
        self.description, self.rowcount, self.lastrowid, self.arraysize, self.row_factory = None, -1, None, 1, connection.row_factory
        self._rows, self._closed = iter(()), False

    def _open(self):
        if self._closed:
            raise ProgrammingError("Cannot operate on a closed cursor.")
        return self.connection._open()

    def _run(self, sql, toks, params):
        def bind(p):
            if isinstance(params, dict):
                out = [None] * p.n
                for name, i in p.names.items():
                    if name[1:] not in params:
                        raise ProgrammingError(f"You did not supply a value for binding parameter {name}.")
                    out[i - 1] = _bind_one(params[name[1:]], repr(name))
                return out
            if len(params) != p.n:
                raise ProgrammingError(f"Incorrect number of bindings supplied. The current statement uses {p.n}, and there are {len(params)} supplied.")
            return [_bind_one(v, i + 1) for i, v in enumerate(params)]
        c = self.connection
        db = c._db
        change = toks[0][1].upper() in ("INSERT", "UPDATE", "DELETE", "REPLACE")
        if change and c.isolation_level is not None and db.undo is None:
            db.begin()
        return db.run(sql, toks, bind, True)

    def _statement(self, sql):
        if not isinstance(sql, str):
            raise TypeError(f"execute() argument 1 must be str, not {type(sql).__name__}")
        cache = self.connection._cache
        parts = cache.get(sql)
        if parts is None:
            if len(cache) > 128:
                cache.clear()
            parts = cache[sql] = _sql.split(sql)
        if len(parts) > 1:
            raise ProgrammingError("You can only execute one statement at a time.")
        return parts

    def execute(self, sql, parameters=()):
        db = self._open()
        self.description, self._rows, self.rowcount = None, iter(()), -1
        for toks in self._statement(sql):
            names, rows, self.rowcount = self._run(sql, toks, parameters)
            if names is not None:
                self.description = tuple((n, None, None, None, None, None, None) for n in names)
                self._rows = iter(rows)
            self.lastrowid = db.lastrowid or 0
        return self

    def executemany(self, sql, seq):
        db = self._open()
        self.description, self._rows, total = None, iter(()), 0
        for toks in self._statement(sql):
            if toks[0][1].upper() not in ("INSERT", "UPDATE", "DELETE", "REPLACE"):
                raise ProgrammingError("executemany() can only execute DML statements.")
            for params in seq:
                total += self._run(sql, toks, params)[2]
        self.rowcount = total
        return self

    def executescript(self, script):
        db = self._open()
        db.commit()
        for toks in _sql.split(script):
            def bind(p):
                return [None] * p.n
            db.run(script, toks, bind, True)
        return self

    def _wrap(self, row):
        c = self.connection
        if c.text_factory is not str:
            row = tuple(c.text_factory(v.encode()) if type(v) is str else v for v in row)
        return row if self.row_factory is None else self.row_factory(self, row)

    def fetchone(self):
        self._open()
        for row in self._rows:
            return self._wrap(row)

    def fetchmany(self, size=None):
        out = []
        for _ in range(self.arraysize if size is None else size):
            r = self.fetchone()
            if r is None:
                break
            out.append(r)
        return out

    def fetchall(self):
        self._open()
        return [self._wrap(r) for r in self._rows]

    def __iter__(self): return self

    def __next__(self):
        r = self.fetchone()
        if r is None:
            raise StopIteration
        return r

    def close(self): self._closed = True
    def setinputsizes(self, sizes): pass
    def setoutputsize(self, size, column=None): pass


class Connection:
    __module__ = "sqlite3"

    def __init__(self, database, timeout=5.0, detect_types=0, isolation_level="", check_same_thread=True, factory=None, cached_statements=128, uri=False):
        if detect_types:
            raise NotSupportedError("LeanPython's sqlite3 does not support detect_types")
        if hasattr(database, "__fspath__"):
            database = database.__fspath__()
        if uri and database.startswith("file:"):
            raise NotSupportedError("LeanPython's sqlite3 does not support URI file names")
        self._db, self._cache = _sql.Database(database), {}
        self.isolation_level, self.row_factory, self.text_factory = isolation_level, None, str

    def _open(self):
        if self._db is None:
            raise ProgrammingError("Cannot operate on a closed database.")
        return self._db

    def cursor(self, factory=Cursor):
        self._open()
        return factory(self)

    def execute(self, sql, parameters=()): return self.cursor().execute(sql, parameters)
    def executemany(self, sql, seq): return self.cursor().executemany(sql, seq)
    def executescript(self, script): return self.cursor().executescript(script)
    def commit(self): self._open().commit()
    def rollback(self): self._open().rollback()

    def close(self):
        if self._db is not None:
            self._db.rollback()
            self._db = None

    def create_function(self, name, narg, func, *, deterministic=False): self._open().functions[name.lower()] = func
    @property
    def in_transaction(self): return self._open().undo is not None
    @property
    def total_changes(self): return self._open().changes
    def __enter__(self): return self

    def __exit__(self, t, v, tb):
        if t is None:
            self.commit()
        else:
            self.rollback()
        return False


def connect(database, timeout=5.0, detect_types=0, isolation_level="", check_same_thread=True, factory=Connection, cached_statements=128, uri=False):
    return factory(database, timeout, detect_types, isolation_level, check_same_thread, factory, cached_statements, uri)
