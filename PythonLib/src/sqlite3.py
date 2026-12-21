"""Exception hierarchy of sqlite3. LeanPython has no SQL engine, so `connect` fails explicitly."""
from _unsupported import unavailable as _unavailable


class Warning(Exception): pass
class Error(Exception): pass
class InterfaceError(Error): pass
class DatabaseError(Error): pass
class OperationalError(DatabaseError): pass
class IntegrityError(DatabaseError): pass
class ProgrammingError(DatabaseError): pass
class DataError(DatabaseError): pass
class InternalError(DatabaseError): pass
class NotSupportedError(DatabaseError): pass
class Row: pass
class Cursor: pass


class Connection:
    def __init__(self, *a, **k):
        raise NotSupportedError("sqlite3 is not available in LeanPython")


connect = _unavailable("sqlite3.connect", NotSupportedError)
PARSE_DECLTYPES, PARSE_COLNAMES = 1, 2
