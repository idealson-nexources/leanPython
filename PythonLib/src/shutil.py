"""File operations."""
import os
import _os


class Error(OSError):
    pass


class SameFileError(Error):
    pass


def copyfileobj(a, b, length=0):
    b.write(a.read())


def copyfile(src, dst, *, follow_symlinks=True):
    _os.write(os.fspath(dst), _os.read(os.fspath(src)))
    return dst


def copy(src, dst, *, follow_symlinks=True):
    if os.path.isdir(dst):
        dst = os.path.join(dst, os.path.basename(src))
    return copyfile(src, dst)


copy2 = copy


def ignore_patterns(*pats):
    import fnmatch
    return lambda path, names: {n for p in pats for n in fnmatch.filter(names, p)}


def copytree(src, dst, symlinks=False, ignore=None, copy_function=copy2, ignore_dangling_symlinks=False, dirs_exist_ok=False):
    names = os.listdir(src)
    skip = ignore(os.fspath(src), names) if ignore else ()
    os.makedirs(dst, exist_ok=dirs_exist_ok)
    for n in names:
        if n in skip:
            continue
        a, b = os.path.join(src, n), os.path.join(dst, n)
        if os.path.isdir(a):
            copytree(a, b, symlinks, ignore, copy_function, False, dirs_exist_ok)
        else:
            copy_function(a, b)
    return dst


def rmtree(path, ignore_errors=False, onerror=None, *, onexc=None, dir_fd=None):
    try:
        for n in os.listdir(path):
            p = os.path.join(path, n)
            if os.path.isdir(p):
                rmtree(p, ignore_errors)
            else:
                os.unlink(p)
        os.rmdir(path)
    except OSError:
        if not ignore_errors:
            raise


def move(src, dst, copy_function=copy2):
    if os.path.isdir(dst):
        dst = os.path.join(dst, os.path.basename(src))
    os.rename(src, dst)
    return dst


def which(cmd, mode=1, path=None):
    if "/" in cmd:
        return cmd if os.path.exists(cmd) else None
    for d in (path or os.environ.get("PATH", "")).split(":"):
        p = os.path.join(d, cmd)
        if os.path.isfile(p):
            return p
    return None


def get_terminal_size(fallback=(80, 24)):
    try:
        c, r = int(os.environ.get("COLUMNS", 0)), int(os.environ.get("LINES", 0))
    except ValueError:
        c = r = 0
    return os.terminal_size((c if c > 0 else fallback[0], r if r > 0 else fallback[1]))


def disk_usage(path):
    from collections import namedtuple
    return namedtuple("usage", "total used free")(0, 0, 0)
