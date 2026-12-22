"""Reading and writing gzip files, whole file at a time."""
import builtins
import io
import os
import time
import zlib

FTEXT, FHCRC, FEXTRA, FNAME, FCOMMENT = 1, 2, 4, 8, 16


class BadGzipFile(OSError):
    pass


def compress(data, compresslevel=9, *, mtime=None):
    t = int(time.time() if mtime is None else mtime)
    b = zlib.compress(data, compresslevel, 31)
    return b[:4] + t.to_bytes(4, "little") + b[8:9] + b"\xff" + b[10:]


def decompress(data):
    out = []
    while data := data.lstrip(b"\0") if out else data:
        if data[:2] != b"\x1f\x8b":
            raise BadGzipFile(f"Not a gzipped file ({data[:2]!r})")
        d = zlib.decompressobj(31)
        try:
            out.append(d.decompress(data))
        except zlib.error as e:
            if "data check" in str(e):
                raise BadGzipFile("CRC check failed") from None
            raise
        if not d.eof:
            raise EOFError("Compressed file ended before the end-of-stream marker was reached")
        data = d.unused_data
    return b"".join(out)


class GzipFile(io.BytesIO):
    def __init__(self, filename=None, mode=None, compresslevel=9, fileobj=None, mtime=None):
        mode = (mode or "rb").replace("t", "").replace("b", "")
        if mode not in ("r", "w", "a", "x"):
            raise ValueError(f"Invalid mode: {mode!r}")
        self._own = None if fileobj else builtins.open(filename, mode + "b")
        self.fileobj, self.mode, self._level, self.mtime = fileobj or self._own, mode, compresslevel, mtime
        self.name = os.fspath(filename) if filename else getattr(fileobj, "name", "")
        super().__init__(decompress(self.fileobj.read()) if mode == "r" else b"")

    def readable(self):
        return self.mode == "r"

    def writable(self):
        return self.mode != "r"

    def read(self, size=-1):
        if self.mode != "r":
            raise OSError(9, "read() on write-only GzipFile object")
        return super().read(size)

    def write(self, data):
        if self.mode == "r":
            raise OSError(9, "write() on read-only GzipFile object")
        return super().write(data)

    def close(self):
        if self.closed:
            return
        if self.mode != "r":
            self.fileobj.write(compress(self.getvalue(), self._level, mtime=self.mtime))
        if self._own:
            self._own.close()
        super().close()


def open(filename, mode="rb", compresslevel=9, encoding=None, errors=None, newline=None):
    if "t" in mode and "b" in mode:
        raise ValueError(f"Invalid mode: {mode!r}")
    f = GzipFile(filename, mode, compresslevel) if isinstance(filename, (str, bytes, os.PathLike)) else GzipFile(None, mode, compresslevel, filename)
    return io.TextIOWrapper(f, encoding, errors, newline) if "t" in mode else f

