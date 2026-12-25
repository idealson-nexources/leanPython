# Modules that need a library which the system may not have: all ways to ask agree, before and after their import.
import importlib.util
import pkgutil
import sys

NAMES = ["_crypt", "_ctypes", "_curses", "_curses_panel", "_dbm", "_gdbm", "_sqlite3", "_ssl", "_tkinter", "_uuid", "readline"]


def listed():
    return set(sys.builtin_module_names) | {m.name for m in pkgutil.iter_modules()}


def importable(name):
    try:
        return importlib.import_module(name).__spec__.name == name
    except ModuleNotFoundError as e:
        assert e.name == name and str(e) == f"No module named {name!r}"
        return False


first = listed()
print(first == listed(), len(sys.builtin_module_names) == len(set(sys.builtin_module_names)))
for name in NAMES:
    there = importlib.util.find_spec(name) is not None
    print(name, there == (name in first), there == importable(name), there == (name in listed()), there == (name in sys.modules))
print(first == listed(), sorted(sys.builtin_module_names) == list(sys.builtin_module_names))
for name in NAMES:
    if name in sys.modules:
        assert importlib.reload(sys.modules[name]) is sys.modules[name]
        assert importlib.util.module_from_spec(importlib.util.find_spec(name)).__name__ == name
