"""Helpers for modules that exist only so that programs mentioning them can be imported."""


def unavailable(name, exc=NotImplementedError):
    """A callable that reports the missing feature when it is used."""
    def missing(*args, **kwargs):
        raise exc(f"{name} is not available in LeanPython")
    missing.__name__ = missing.__qualname__ = name.rpartition(".")[2]
    return missing


def unavailable_class(name, bases=(), **ns):
    def __init__(self, *args, **kwargs):
        raise NotImplementedError(f"{name} is not available in LeanPython")
    short = name.rpartition(".")[2]
    return type(short, bases, {"__init__": __init__, "__module__": name.rpartition(".")[0], **ns})
