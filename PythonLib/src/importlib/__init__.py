"""Import machinery helpers."""
import sys as _sys


def import_module(name, package=None):
    if name.startswith("."):
        if not package:
            raise TypeError(f"the 'package' argument is required to perform a relative import for {name!r}")
        n = len(name) - len(name.lstrip("."))
        parts = package.split(".")
        if n > len(parts):
            raise ImportError("attempted relative import beyond top-level package")
        name = ".".join(parts[:len(parts) - n + 1] + ([name[n:]] if name[n:] else []))
    __import__(name)
    return _sys.modules[name]


def invalidate_caches(): pass


def reload(module):
    name = module.__name__
    del _sys.modules[name]
    try:
        __import__(name)
    except BaseException:
        _sys.modules[name] = module
        raise
    module.__dict__.update(_sys.modules[name].__dict__)
    _sys.modules[name] = module
    return module
