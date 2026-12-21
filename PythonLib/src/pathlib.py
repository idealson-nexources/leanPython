"""Object-oriented filesystem paths."""
import os
import re as _re


class PurePath:
    def __new__(cls, *args):
        if cls is Path:
            cls = PosixPath
        elif cls is PurePath:
            cls = PurePosixPath
        return object.__new__(cls)

    def __init__(self, *args):
        p = os.path.join(*[os.fspath(a) for a in args]) if args else ""
        root = "//" if p.startswith("//") and not p.startswith("///") else "/" if p.startswith("/") else ""
        parts = [x for x in p.split("/") if x and x != "."]
        self._root, self._tail = root, parts
        self._str = root + "/".join(parts) or "."

    def __fspath__(self):
        return self._str
    __str__ = as_posix = __fspath__

    def __repr__(self):
        return f"{type(self).__name__}({self._str!r})"

    def __bytes__(self):
        return self._str.encode()

    def __hash__(self):
        return hash(self._str)

    def __eq__(self, o):
        return self._str == o._str if isinstance(o, PurePath) else NotImplemented

    def __lt__(self, o):
        return self.parts < o.parts if isinstance(o, PurePath) else NotImplemented

    def __le__(self, o):
        return self.parts <= o.parts if isinstance(o, PurePath) else NotImplemented

    def __gt__(self, o):
        return self.parts > o.parts if isinstance(o, PurePath) else NotImplemented

    def __ge__(self, o):
        return self.parts >= o.parts if isinstance(o, PurePath) else NotImplemented

    def with_segments(self, *a):
        return type(self)(*a)

    def __truediv__(self, o):
        try:
            return self.with_segments(self, o)
        except TypeError:
            return NotImplemented

    def __rtruediv__(self, o):
        return self.with_segments(o, self)

    drive = ""
    root = anchor = property(lambda s: s._root)
    parts = property(lambda s: ((s._root,) if s._root else ()) + tuple(s._tail))
    name = property(lambda s: s._tail[-1] if s._tail else "")

    @property
    def suffix(self):
        n = self.name
        i = n.rfind(".")
        return n[i:] if 0 < i < len(n) - 1 else ""

    @property
    def suffixes(self):
        n = self.name
        return [] if n.endswith(".") else ["." + s for s in n.lstrip(".").split(".")[1:]]

    @property
    def stem(self):
        n = self.name
        i = n.rfind(".")
        return n[:i] if 0 < i < len(n) - 1 else n

    @property
    def parent(self):
        return self.with_segments(self._root + "/".join(self._tail[:-1])) if self._tail else self

    @property
    def parents(self):
        out = []
        p = self
        while p._tail:
            p = p.parent
            out.append(p)
        return tuple(out)

    def joinpath(self, *a):
        return self.with_segments(self, *a)

    def with_name(self, name):
        if not self.name:
            raise ValueError(f"{self!r} has an empty name")
        if not name or "/" in name or name == ".":
            raise ValueError(f"Invalid name {name!r}")
        return self.with_segments(self._root + "/".join(self._tail[:-1] + [name]))

    def with_stem(self, stem):
        return self.with_name(stem + self.suffix)

    def with_suffix(self, suffix):
        if suffix and (not suffix.startswith(".") or suffix == "." or "/" in suffix):
            raise ValueError(f"Invalid suffix {suffix!r}")
        n = self.name
        if not n:
            raise ValueError(f"{self!r} has an empty name")
        return self.with_name((n[:-len(self.suffix)] if self.suffix else n) + suffix)

    def is_absolute(self):
        return bool(self._root)

    def is_relative_to(self, other, *a):
        o = self.with_segments(other, *a)
        return self.parts[:len(o.parts)] == o.parts

    def relative_to(self, other, *a, walk_up=False):
        o = self.with_segments(other, *a)
        n = len(o.parts)
        if self.parts[:n] == o.parts:
            return self.with_segments(*self.parts[n:])
        if walk_up and self._root == o._root:
            return self.with_segments(os.path.relpath(self._str, o._str))
        raise ValueError(f"{str(self)!r} is not in the subpath of {str(o)!r}")

    def match(self, pattern, *, case_sensitive=None):
        pat = PurePosixPath(pattern)
        a, b = self.parts, pat.parts
        if len(b) > len(a) or (pat._root and len(a) != len(b)):
            return False
        return all(_glob_re(q).fullmatch(p) for p, q in zip(reversed(a), reversed(b)))

    def as_uri(self):
        if not self._root:
            raise ValueError("relative path can't be expressed as a file URI")
        from urllib.parse import quote
        return "file://" + quote(self._str)


def _glob_re(pat):
    import fnmatch
    return _re.compile(fnmatch.translate(pat))


class PurePosixPath(PurePath):
    pass


class PureWindowsPath(PurePath):
    pass


class Path(PurePath):
    @classmethod
    def cwd(cls):
        return cls(os.getcwd())

    @classmethod
    def home(cls):
        return cls(os.path.expanduser("~"))

    def exists(self, *, follow_symlinks=True):
        return os.path.exists(self._str)

    def is_file(self):
        return os.path.isfile(self._str)

    def is_dir(self):
        return os.path.isdir(self._str)

    def is_symlink(self):
        return False

    def stat(self, *, follow_symlinks=True):
        return os.stat(self._str)
    lstat = stat

    def open(self, mode="r", buffering=-1, encoding=None, errors=None, newline=None):
        return open(self._str, mode, buffering, encoding, errors, newline)

    def read_text(self, encoding=None, errors=None):
        with self.open("r", encoding=encoding, errors=errors) as f:
            return f.read()

    def read_bytes(self):
        with self.open("rb") as f:
            return f.read()

    def write_text(self, data, encoding=None, errors=None, newline=None):
        if not isinstance(data, str):
            raise TypeError(f"data must be str, not {type(data).__name__}")
        with self.open("w", encoding=encoding, errors=errors, newline=newline) as f:
            return f.write(data)

    def write_bytes(self, data):
        with self.open("wb") as f:
            return f.write(data)

    def iterdir(self):
        for n in os.listdir(self._str):
            yield self / n

    def _select(self, parts):
        if not parts:
            yield self
            return
        p, rest = parts[0], parts[1:]
        if p == "**":
            yield from self._select(rest) if rest else iter([self])
            for c in sorted(self.iterdir()):
                if c.is_dir():
                    yield from c._select(parts)
        elif any(ch in p for ch in "*?["):
            rx = _glob_re(p)
            for c in sorted(self.iterdir()):
                if rx.fullmatch(c.name) and (not rest or c.is_dir()):
                    yield from c._select(rest)
        else:
            c = self / p
            if c.exists():
                yield from c._select(rest)

    def glob(self, pattern, *, case_sensitive=None):
        parts = PurePosixPath(pattern)._tail
        if not parts:
            raise ValueError(f"Unacceptable pattern: {pattern!r}")
        return self._select(parts) if self.is_dir() else iter(())

    def rglob(self, pattern, *, case_sensitive=None):
        return self.glob("**/" + os.fspath(pattern))

    def walk(self, top_down=True, on_error=None, follow_symlinks=False):
        for d, ds, fs in os.walk(self._str, top_down):
            yield self.with_segments(d), ds, fs

    def mkdir(self, mode=0o777, parents=False, exist_ok=False):
        if self.exists():
            if not exist_ok or not self.is_dir():
                raise FileExistsError(17, "File exists", self._str)
            return
        if parents:
            os.makedirs(self._str)
        else:
            if not self.parent.exists():
                raise FileNotFoundError(2, "No such file or directory", self._str)
            os.mkdir(self._str)

    def rmdir(self):
        os.rmdir(self._str)

    def unlink(self, missing_ok=False):
        if missing_ok and not self.exists():
            return
        os.unlink(self._str)

    def touch(self, mode=0o666, exist_ok=True):
        if self.exists():
            if not exist_ok:
                raise FileExistsError(17, "File exists", self._str)
        else:
            self.write_bytes(b"")

    def rename(self, target):
        os.rename(self._str, target)
        return self.with_segments(target)
    replace = rename

    def absolute(self):
        return self if self._root else self.with_segments(os.getcwd(), self)

    def resolve(self, strict=False):
        if strict and not self.exists():
            raise FileNotFoundError(2, "No such file or directory", self._str)
        return self.with_segments(os.path.realpath(self._str))

    def expanduser(self):
        return self.with_segments(os.path.expanduser(self._str))

    def samefile(self, o):
        return os.path.samefile(self._str, o)

    def chmod(self, mode, *, follow_symlinks=True):
        pass


class PosixPath(Path, PurePosixPath):
    pass


class WindowsPath(Path):
    pass


os.PathLike.register(PurePath)
