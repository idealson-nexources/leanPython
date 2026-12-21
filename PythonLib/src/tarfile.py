"""Exceptions and entry points of tarfile; archives cannot be read or written."""
from _unsupported import unavailable, unavailable_class


class TarError(Exception): pass
class ReadError(TarError): pass
class CompressionError(TarError): pass


TarFile, TarInfo = unavailable_class("tarfile.TarFile"), unavailable_class("tarfile.TarInfo")
open = unavailable("tarfile.open")
def is_tarfile(name): return False
