"""Temporary files and directories."""
import os
import shutil
import _os
from io import TextIOWrapper, BytesIO, StringIO

tempdir = None


def gettempdir():
    return tempdir or os.environ.get("TMPDIR") or "/tmp"


def _name(suffix, prefix, dir):
    while True:
        p = os.path.join(dir or gettempdir(), (prefix if prefix is not None else "tmp") + _os.urandom(4).hex() + (suffix or ""))
        if not os.path.exists(p):
            return p


def mkdtemp(suffix=None, prefix=None, dir=None):
    p = _name(suffix, prefix, dir)
    os.mkdir(p)
    return p


def mkstemp(suffix=None, prefix=None, dir=None, text=False):
    p = _name(suffix, prefix, dir)
    open(p, "wb").close()
    return 3, p


def mktemp(suffix="", prefix="tmp", dir=None):
    return _name(suffix, prefix, dir)


class TemporaryDirectory:
    def __init__(self, suffix=None, prefix=None, dir=None, ignore_cleanup_errors=False, *, delete=True):
        self.name = mkdtemp(suffix, prefix, dir)
        self._delete = delete

    def __enter__(self):
        return self.name

    def __exit__(self, *exc):
        if self._delete:
            self.cleanup()

    def cleanup(self):
        shutil.rmtree(self.name, ignore_errors=True)


class _TempFile:
    def __init__(self, f, path, delete):
        self.file, self.name, self.delete = f, path, delete

    def __getattr__(self, n):
        return getattr(self.file, n)

    def __iter__(self):
        return iter(self.file)

    def __enter__(self):
        return self

    def close(self):
        self.file.close()
        if self.delete and os.path.exists(self.name):
            os.unlink(self.name)

    def __exit__(self, *exc):
        self.close()


def NamedTemporaryFile(mode="w+b", buffering=-1, encoding=None, newline=None, suffix=None, prefix=None, dir=None, delete=True, *, errors=None,
                       delete_on_close=True):
    p = _name(suffix, prefix, dir)
    return _TempFile(open(p, mode, encoding=encoding, newline=newline), p, delete)


TemporaryFile = NamedTemporaryFile


def SpooledTemporaryFile(max_size=0, mode="w+b", *a, **k):
    return BytesIO() if "b" in mode else StringIO()
