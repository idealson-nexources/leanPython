"""Operating system interface."""
import sys
import abc
import _os
import errno as _errno
from os import path

name = "posix"
sep = "/"
altsep = None
extsep = "."
pathsep = ":"
linesep = "\n"
curdir = "."
pardir = ".."
devnull = "/dev/null"
O_RDONLY, O_WRONLY, O_RDWR, O_CREAT, O_EXCL, O_TRUNC, O_APPEND = 0, 1, 2, 64, 128, 512, 1024
F_OK, R_OK, W_OK, X_OK = 0, 4, 2, 1
error = OSError


class PathLike(abc.ABC):
    @abc.abstractmethod
    def __fspath__(self):
        raise NotImplementedError

    @classmethod
    def __subclasshook__(cls, C):
        return hasattr(C, "__fspath__") if cls is PathLike else NotImplemented

    def __class_getitem__(cls, item):
        from types import GenericAlias
        return GenericAlias(cls, item)


def fspath(p):
    if isinstance(p, (str, bytes)):
        return p
    try:
        f = type(p).__fspath__
    except AttributeError:
        raise TypeError(f"expected str, bytes or os.PathLike object, not {type(p).__name__}") from None
    return f(p)


def _p(p):
    p = fspath(p)
    return p.decode() if isinstance(p, bytes) else p


def fsencode(p):
    p = fspath(p)
    return p.encode() if isinstance(p, str) else p


def fsdecode(p):
    return _p(p)


class _Environ(dict):
    def __setitem__(self, k, v):
        if not isinstance(k, str) or not isinstance(v, str):
            raise TypeError(f"str expected, not {type(v if isinstance(k, str) else k).__name__}")
        super().__setitem__(k, v)

    def __repr__(self):
        return f"environ({dict.__repr__(self)})"

    def copy(self):
        return dict(self)


environ = _Environ(_os.environ())


def getenv(key, default=None):
    return environ.get(key, default)


def putenv(k, v):
    environ[k] = v


def unsetenv(k):
    environ.pop(k, None)


getcwd = _os.getcwd
getpid = _os.getpid
urandom = _os.urandom


def getppid():
    return 1


def getuid():
    return 0


getgid = geteuid = getegid = getuid


def cpu_count():
    return 1


def getlogin():
    return environ.get("USER", "root")


class uname_result(tuple):
    sysname, nodename, release, version, machine = (property(lambda s, i=i: s[i]) for i in range(5))

    def __repr__(self):
        return "posix.uname_result(sysname=%r, nodename=%r, release=%r, version=%r, machine=%r)" % self


def uname():
    import platform
    u = platform.uname()
    return uname_result(tuple(u)[:5])


def listdir(p="."):
    return _os.listdir(_p(p))


def strerror(n):
    return {2: "No such file or directory", 13: "Permission denied", 17: "File exists"}.get(n, f"Unknown error {n}")


def _missing(p):
    raise FileNotFoundError(2, "No such file or directory", p)


class stat_result(tuple):
    def __new__(cls, *v):
        return tuple.__new__(cls, v)
    st_mode = property(lambda s: s[0])
    st_size = property(lambda s: s[6])
    st_mtime = property(lambda s: s[8])
    st_atime = st_ctime = st_mtime
    st_mtime_ns = property(lambda s: int(s[8] * 10**9))
    st_uid = st_gid = st_ino = st_dev = property(lambda s: 0)


def stat(p, *, dir_fd=None, follow_symlinks=True):
    p = _p(p)
    r = _os.stat(p)
    if r is None:
        _missing(p)
    k, size, mt = r
    return stat_result(0o040755 if k == "dir" else 0o100644, 0, 0, 1, 0, 0, size, mt, mt, mt)


lstat = stat


def access(p, mode):
    return _os.stat(_p(p)) is not None


def mkdir(p, mode=0o777):
    p = _p(p)
    if _os.stat(p) is not None:
        raise FileExistsError(17, "File exists", p)
    _os.mkdir(p)


def makedirs(name, mode=0o777, exist_ok=False):
    name = _p(name)
    head, tail = path.split(name)
    if not tail:
        head, tail = path.split(head)
    if head and tail and not path.exists(head):
        makedirs(head, exist_ok=True)
    if path.exists(name):
        if not exist_ok or not path.isdir(name):
            raise FileExistsError(17, "File exists", name)
        return
    _os.mkdir(name)


def remove(p):
    p = _p(p)
    r = _os.stat(p)
    if r is None:
        _missing(p)
    if r[0] == "dir":
        raise IsADirectoryError(21, "Is a directory", p)
    _os.remove(p)


unlink = remove


def rmdir(p):
    p = _p(p)
    if _os.stat(p) is not None and _os.listdir(p):
        raise OSError(39, "Directory not empty", p)
    _os.rmdir(p)


def removedirs(p):
    rmdir(p)


def rename(a, b):
    _os.rename(_p(a), _p(b))


replace = rename


def chmod(p, mode):
    pass


def utime(p, times=None):
    pass


def kill(pid, sig):
    raise PermissionError(1, "Operation not permitted")


class DirEntry:
    def __init__(self, d, name):
        self.name = name
        self.path = path.join(d, name)

    def is_dir(self, *, follow_symlinks=True):
        return path.isdir(self.path)

    def is_file(self, *, follow_symlinks=True):
        return path.isfile(self.path)

    def is_symlink(self):
        return False

    def stat(self):
        return stat(self.path)

    def __fspath__(self):
        return self.path

    def __repr__(self):
        return f"<DirEntry {self.name!r}>"


class scandir:
    def __init__(self, p="."):
        self._it = iter([DirEntry(_p(p), n) for n in listdir(p)])

    def __iter__(self):
        return self._it

    def __enter__(self):
        return self

    def __exit__(self, *a):
        pass

    def close(self):
        pass


def walk(top, topdown=True, onerror=None, followlinks=False):
    top = _p(top)
    try:
        names = listdir(top)
    except OSError as e:
        if onerror:
            onerror(e)
        return
    dirs = [n for n in names if path.isdir(path.join(top, n))]
    files = [n for n in names if n not in dirs]
    if topdown:
        yield top, dirs, files
    for d in dirs:
        yield from walk(path.join(top, d), topdown, onerror, followlinks)
    if not topdown:
        yield top, dirs, files


def _exit(n):
    raise SystemExit(n)


def system(cmd):
    return _os.run(["/bin/sh", "-c", cmd], None, None)[0]


class terminal_size(tuple):
    columns, lines = (property(lambda s, i=i: s[i]) for i in range(2))

    def __repr__(self):
        return "os.terminal_size(columns=%d, lines=%d)" % self


def get_terminal_size(fd=1):
    return terminal_size((80, 24))


def fsync(fd):
    pass


def close(fd):
    pass
