"""Loading modules from files."""
import sys as _sys
import types as _types


class _Loader:
    def __init__(self, name, path):
        self.name, self.path = name, path

    def exec_module(self, module):
        with open(self.path) as f:
            exec(compile(f.read(), self.path, "exec"), module.__dict__)


class ModuleSpec:
    def __init__(self, name, loader=None, origin=None):
        self.name, self.loader, self.origin = name, loader, origin


def spec_from_file_location(name, location=None, **kw):
    return ModuleSpec(name, _Loader(name, str(location)), str(location))


def module_from_spec(spec):
    m = _types.ModuleType(spec.name)
    m.__file__, m.__spec__ = spec.origin, spec
    return m


def find_spec(name, package=None):
    import os
    if name in _sys.modules:
        m = _sys.modules[name]
        return ModuleSpec(name, None, getattr(m, "__file__", None))
    from _tools import embedded_names
    if name in embedded_names():
        return ModuleSpec(name, None, "frozen")
    p = name.replace(".", "/")
    for d in _sys.path:
        for q in (f"{p}/__init__.py", f"{p}.py"):
            q = os.path.join(d, q)
            if os.path.exists(q):
                return ModuleSpec(name, _Loader(name, q), q)
    return None
