"""POSIX path manipulation."""
import _os

sep = "/"
curdir, pardir, extsep, pathsep, altsep = ".", "..", ".", ":", None


def _s(p):
    if isinstance(p, (str, bytes)):
        return p
    if hasattr(type(p), "__fspath__"):
        return p.__fspath__()
    raise TypeError(f"expected str, bytes or os.PathLike object, not {type(p).__name__}")


def isabs(p):
    return _s(p).startswith("/")


def join(a, *ps):
    r = _s(a)
    for p in map(_s, ps):
        if p.startswith("/"):
            r = p
        elif not r or r.endswith("/"):
            r += p
        else:
            r += "/" + p
    return r


def split(p):
    p = _s(p)
    i = p.rfind("/") + 1
    head, tail = p[:i], p[i:]
    if head and head != "/" * len(head):
        head = head.rstrip("/")
    return head, tail


def splitext(p):
    p = _s(p)
    i = p.rfind("/") + 1
    base = p[i:]
    j = base.rfind(".")
    if j <= 0 or not base[:j].strip("."):
        return p, ""
    return p[:i + j], base[j:]


def splitdrive(p):
    return "", _s(p)


def basename(p):
    return split(p)[1]


def dirname(p):
    return split(p)[0]


def normcase(p):
    return _s(p)


def normpath(p):
    p = _s(p)
    if not p:
        return "."
    root = "//" if p.startswith("//") and not p.startswith("///") else "/" if p.startswith("/") else ""
    out = []
    for c in p.split("/"):
        if c in ("", "."):
            continue
        if c != ".." or (not root and not out) or (out and out[-1] == ".."):
            out.append(c)
        elif out:
            out.pop()
    return root + "/".join(out) or "."


def abspath(p):
    p = _s(p)
    return normpath(p if isabs(p) else join(_os.getcwd(), p))


def realpath(p, *, strict=False):
    p = abspath(p)
    if _os.stat(p) is None:
        h, t = split(p)
        return p if h == p else join(realpath(h), t)
    return _os.realpath(p)


def relpath(p, start="."):
    a = [x for x in abspath(start).split("/") if x]
    b = [x for x in abspath(p).split("/") if x]
    i = 0
    while i < min(len(a), len(b)) and a[i] == b[i]:
        i += 1
    return "/".join([".."] * (len(a) - i) + b[i:]) or "."


def exists(p):
    try:
        return _os.stat(_s(p)) is not None
    except TypeError:
        return False


lexists = exists


def isfile(p):
    r = _os.stat(_s(p))
    return r is not None and r[0] == "file"


def isdir(p):
    r = _os.stat(_s(p))
    return r is not None and r[0] == "dir"


def islink(p):
    return False


def ismount(p):
    return _s(p) == "/"


def samefile(a, b):
    return realpath(a) == realpath(b)


def getsize(p):
    import os
    return os.stat(p).st_size


def getmtime(p):
    import os
    return os.stat(p).st_mtime


getctime = getatime = getmtime


def expanduser(p):
    p = _s(p)
    if p == "~" or p.startswith("~/"):
        return (_os.getenv("HOME") or "/root") + p[1:]
    return p


def expandvars(p):
    import re
    import os
    return re.sub(r"\$(\w+|\{[^}]*\})", lambda m: os.environ.get(m.group(1).strip("{}"), m.group()), _s(p))


def commonprefix(m):
    if not m:
        return ""
    a, b = min(m), max(m)
    for i, c in enumerate(a):
        if c != b[i]:
            return a[:i]
    return a


def commonpath(ps):
    ls = [[c for c in _s(p).split("/") if c and c != "."] for p in ps]
    a, b = min(ls), max(ls)
    n = 0
    while n < len(a) and a[n] == b[n]:
        n += 1
    return ("/" if isabs(ps[0]) else "") + "/".join(a[:n])
