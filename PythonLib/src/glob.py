"""Filename globbing."""
import os


def iglob(pathname, *, root_dir=None, recursive=False, include_hidden=False):
    from pathlib import Path
    p = os.fspath(pathname)
    base = "/" if p.startswith("/") else (root_dir or ".")
    for r in Path(base).glob(p.lstrip("/")):
        s = str(r)
        if not include_hidden and any(x.startswith(".") and x not in (".", "..") for x in s.split("/")) and "/." not in p and not p.startswith("."):
            continue
        yield s


def glob(pathname, **kw):
    return list(iglob(pathname, **kw))


def escape(p):
    return "".join("[" + c + "]" if c in "*?[" else c for c in p)
