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


for _c in (Warning, Error, InterfaceError, DatabaseError, OperationalError, IntegrityError, ProgrammingError, DataError, InternalError, NotSupportedError):
    _c.__module__ = "sqlite3"
