"""Streams and files."""
import _os
import abc

SEEK_SET, SEEK_CUR, SEEK_END = 0, 1, 2
DEFAULT_BUFFER_SIZE = 8192


class UnsupportedOperation(OSError, ValueError):
    pass


class IOBase(metaclass=abc.ABCMeta):
    closed = False

    def __enter__(self):
        self._check()
        return self

    def __exit__(self, *exc):
        self.close()

    def _check(self):
        if self.closed:
            raise ValueError("I/O operation on closed file.")

    def close(self):
        if not self.closed:
            self.flush()
            self.closed = True

    def flush(self):
        pass

    def __iter__(self):
        return self

    def __next__(self):
        l = self.readline()
        if not l:
            raise StopIteration
        return l

    def readlines(self, hint=-1):
        return list(self)

    def writelines(self, lines):
        for l in lines:
            self.write(l)

    def readable(self):
        return False

    def writable(self):
        return False

    def seekable(self):
        return False

    def isatty(self):
        return False

    def fileno(self):
        raise UnsupportedOperation("fileno")


class RawIOBase(IOBase):
    pass


class BufferedIOBase(IOBase):
    pass


class TextIOBase(IOBase):
    encoding = "utf-8"
    errors = "strict"


class BytesIO(BufferedIOBase):
    def __init__(self, initial_bytes=b""):
        self._b = bytearray(initial_bytes)
        self._p = 0

    def getvalue(self):
        self._check()
        return bytes(self._b)

    def getbuffer(self):
        return memoryview(self._b)

    def read(self, size=-1):
        self._check()
        end = len(self._b) if size is None or size < 0 else self._p + size
        r = bytes(self._b[self._p:end])
        self._p += len(r)
        return r
    read1 = read

    def readinto(self, b):
        r = self.read(len(b))
        b[:len(r)] = r
        return len(r)

    def readline(self, size=-1):
        self._check()
        i = self._b.find(b"\n", self._p)
        end = len(self._b) if i < 0 else i + 1
        if size is not None and size >= 0:
            end = min(end, self._p + size)
        r = bytes(self._b[self._p:end])
        self._p += len(r)
        return r

    def write(self, b):
        self._check()
        if isinstance(b, str):
            raise TypeError("a bytes-like object is required, not 'str'")
        n = len(b)
        if self._p == len(self._b):
            self._b += b
        else:
            if self._p > len(self._b):
                self._b += bytes(self._p - len(self._b))
            self._b[self._p:self._p + n] = b
        self._p += n
        return n

    def seek(self, pos, whence=0):
        self._check()
        if whence == 0 and pos < 0:
            raise ValueError(f"negative seek value {pos}")
        self._p = max(0, pos if whence == 0 else self._p + pos if whence == 1 else len(self._b) + pos)
        return self._p

    def tell(self):
        self._check()
        return self._p

    def truncate(self, size=None):
        size = self._p if size is None else size
        del self._b[size:]
        return size

    def readable(self):
        return True
    writable = seekable = readable


class StringIO(TextIOBase):
    def __init__(self, initial_value="", newline="\n"):
        self._parts = [initial_value or ""]
        self._p = 0
        self._end = True if not initial_value else False
        self.newlines = None

    def _all(self):
        if len(self._parts) != 1:
            self._parts = ["".join(self._parts)]
        return self._parts[0]

    def getvalue(self):
        self._check()
        return self._all()

    def write(self, s):
        self._check()
        if not isinstance(s, str):
            raise TypeError(f"string argument expected, got '{type(s).__name__}'")
        if self._end:
            self._parts.append(s)
            self._p += len(s)
        else:
            t = self._all()
            if self._p > len(t):
                t += "\0" * (self._p - len(t))
            self._parts = [t[:self._p] + s + t[self._p + len(s):]]
            self._p += len(s)
            self._end = self._p >= len(self._parts[0])
        return len(s)

    def read(self, size=-1):
        self._check()
        t = self._all()
        end = len(t) if size is None or size < 0 else self._p + size
        r = t[self._p:end]
        self._p += len(r)
        self._end = self._p >= len(t)
        return r

    def readline(self, size=-1):
        self._check()
        t = self._all()
        i = t.find("\n", self._p)
        end = len(t) if i < 0 else i + 1
        if size is not None and size >= 0:
            end = min(end, self._p + size)
        r = t[self._p:end]
        self._p += len(r)
        self._end = self._p >= len(t)
        return r

    def seek(self, pos, whence=0):
        self._check()
        n = len(self._all())
        self._p = pos if whence == 0 else n if whence == 2 else self._p
        self._end = self._p == n
        return self._p

    def tell(self):
        return self._p

    def truncate(self, size=None):
        size = self._p if size is None else size
        self._parts = [self._all()[:size]]
        self._end = self._p == len(self._parts[0])
        return size

    def readable(self):
        return True
    writable = seekable = readable


class _File(BytesIO):
    """Binary file. Contents are held in memory; appends go to disk immediately, other changes when flushed."""

    def __init__(self, path, mode):
        self.name = path
        self.mode = mode
        self._r = "r" in mode or "+" in mode
        self._w = any(c in mode for c in "wax+")
        self._append = "a" in mode
        exists = _os.stat(path) is not None
        if "x" in mode and exists:
            raise FileExistsError(17, "File exists", path)
        if "r" in mode or (self._append and exists):
            data = _os.read(path)
        else:
            data = b""
            if self._w and not self._append or not exists:
                _os.write(path, b"")
        super().__init__(data)
        self._saved = len(data)
        self._dirty = False
        if self._append:
            self._p = len(data)

    def read(self, size=-1):
        if not self._r:
            raise UnsupportedOperation("not readable")
        return super().read(size)

    def readline(self, size=-1):
        if not self._r:
            raise UnsupportedOperation("not readable")
        return super().readline(size)

    def write(self, b):
        if not self._w:
            raise UnsupportedOperation("not writable")
        if self._append:
            self._p = len(self._b)
        if self._dirty or self._p != len(self._b):
            self._dirty = True
            return super().write(b)
        # written through at once: a file dropped without close() loses nothing
        n = super().write(b)
        _os.append(self.name, bytes(b))
        self._saved = len(self._b)
        return n

    def truncate(self, size=None):
        self._dirty = True
        return super().truncate(size)

    def flush(self):
        if self._dirty:
            if self._append:
                _os.append(self.name, bytes(self._b[self._saved:]))
                self._saved = len(self._b)
            else:
                _os.write(self.name, bytes(self._b))
            self._dirty = False

    def readable(self):
        return self._r

    def writable(self):
        return self._w

    def fileno(self):
        return 3

    def __repr__(self):
        return f"<_io.{'BufferedReader' if not self._w else 'BufferedWriter'} name={self.name!r}>"


class BufferedReader(_File):
    pass


BufferedWriter = BufferedRandom = FileIO = _File


class TextIOWrapper(TextIOBase):
    def __init__(self, buffer, encoding=None, errors=None, newline=None, line_buffering=False, write_through=False):
        self.buffer = buffer
        self.encoding = encoding or "utf-8"
        self.errors = errors or "strict"
        self._nl = newline
        self.name = getattr(buffer, "name", None)
        self.mode = getattr(buffer, "mode", "r").replace("b", "")

    def _dec(self, b):
        s = b.decode(self.encoding, self.errors)
        return s.replace("\r\n", "\n").replace("\r", "\n") if self._nl is None else s

    def write(self, s):
        self._check()
        if not isinstance(s, str):
            raise TypeError(f"write() argument must be str, not {type(s).__name__}")
        t = s.replace("\n", self._nl) if self._nl in ("\r", "\r\n") else s
        self.buffer.write(t.encode(self.encoding, self.errors))
        return len(s)

    def read(self, size=-1):
        self._check()
        if size is None or size < 0:
            return self._dec(self.buffer.read())
        out = []
        while size > 0:
            b = self.buffer.read(1)
            if not b:
                break
            while True:
                try:
                    out.append(b.decode(self.encoding))
                    break
                except UnicodeDecodeError:
                    m = self.buffer.read(1)
                    if not m:
                        raise
                    b += m
            size -= 1
        return "".join(out)

    def readline(self, size=-1):
        self._check()
        return self._dec(self.buffer.readline(size))

    def flush(self):
        self.buffer.flush()

    def close(self):
        if not self.closed:
            self.buffer.close()
            self.closed = True

    def seek(self, pos, whence=0):
        return self.buffer.seek(pos, whence)

    def tell(self):
        return self.buffer.tell()

    def truncate(self, size=None):
        return self.buffer.truncate(size)

    def readable(self):
        return self.buffer.readable()

    def writable(self):
        return self.buffer.writable()

    def seekable(self):
        return True

    def fileno(self):
        return self.buffer.fileno()

    def detach(self):
        return self.buffer

    def __repr__(self):
        return f"<_io.TextIOWrapper name={self.name!r} mode={self.mode!r} encoding={self.encoding!r}>"


def open(file, mode="r", buffering=-1, encoding=None, errors=None, newline=None, closefd=True, opener=None):
    if hasattr(file, "__fspath__"):
        file = file.__fspath__()
    if isinstance(file, bytes):
        file = file.decode()
    if not isinstance(file, str):
        raise TypeError(f"expected str, bytes or os.PathLike object, not {type(file).__name__}")
    if not mode or set(mode) - set("rwaxbt+") or sum(c in mode for c in "rwax") != 1:
        raise ValueError(f"invalid mode: {mode!r}")
    if "b" in mode:
        if "t" in mode:
            raise ValueError("can't have text and binary mode at once")
        if encoding is not None:
            raise ValueError("binary mode doesn't take an encoding argument")
        return _File(file, mode)
    return TextIOWrapper(_File(file, mode.replace("t", "")), encoding, errors, newline)
