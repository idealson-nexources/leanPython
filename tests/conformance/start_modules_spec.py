# Every module has its `__spec__`, also those loaded before `importlib` or while it starts, with the library of the binary and with one on disk
import os
import pathlib
import subprocess
import sys

root = pathlib.Path(__file__).resolve().parent.parent.parent / "PythonLib"
code = """
import sys
import importlib.util
import time
print(time.__spec__, time.__loader__ is time.__spec__.loader, repr(time.__package__), importlib.util.find_spec("time") is time.__spec__)
print([n for n, m in list(sys.modules.items()) if getattr(m, "__spec__", None) is None])
import codecs, encodings
for m in codecs, encodings:
    s = m.__spec__
    print(s.name, s.loader is m.__loader__, s.loader is not None, s.parent == m.__package__, s.submodule_search_locations is not None)
    print(importlib.util.find_spec(m.__name__) is s)
import pyclbr
print(len(pyclbr.readmodule_ex("doctest")))
print([n for n, m in list(sys.modules.items()) if getattr(m, "__spec__", None) is None])
"""
others = [
    "import time, importlib.util; print(time.__spec__)",
    "import zipimport; print(zipimport.zipimporter.__module__)",
    "import zipimport, sys; print(sys.modules['time'].__spec__, zipimport.__spec__.name)",
    "import __hello__, importlib.util; print(__hello__.__spec__)",
    "import time; print(time.__spec__, time.__loader__)",
    "import unittest.mock, sys; print(sys.modules['unittest.mock'].__spec__.name)",
    "import _asyncio, sys; print(sys.modules['_asyncio'].__spec__.name)",
    "import types, sys; m = sys.modules['mine'] = types.ModuleType('mine'); import importlib.util; print(m.__spec__)",
]
for library in None, f"{root}/src{os.pathsep}{root}/cpython":
    env = {k: v for k, v in os.environ.items() if k != "LEANPYTHON_LIB"}
    if library:
        env["LEANPYTHON_LIB"] = library
    for args in [["-c", code], ["-I", "-S", "-c", code], *(["-c", o] for o in others), ["-m", "this_is_not_there"]]:
        r = subprocess.run([sys.executable, *args], env=env, capture_output=True, text=True)
        print(r.stdout + r.stderr.replace(sys.executable, "python"))
