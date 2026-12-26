# Modules that the interpreter holds in itself (`-X frozen_modules`), and those of the library that are files for `importlib`.
import _imp
import importlib.machinery
import importlib.util
import inspect
import os
import re
import subprocess
import sys
import traceback

root = os.path.dirname(os.__file__)


def show(*a):
    print(*(str(x).replace(root, "LIB") for x in a))


import _collections_abc, _sitebuiltins, abc, codecs, genericpath, io, json, ntpath, runpy, site, stat, threading
for m in (os, os.path, abc, io, codecs, stat, site, genericpath, ntpath, _collections_abc, _sitebuiltins, runpy, importlib.util, importlib.machinery,
          json, importlib, threading, sys.modules["_frozen_importlib_external"]):
    s = m.__spec__
    loader = s.loader if isinstance(s.loader, type) else type(s.loader)
    show(repr(m), loader.__name__, s.origin, s.has_location, s.cached is None, m.__file__, hasattr(m, "__cached__"), s.loader_state,
         s.submodule_search_locations, m.__loader__ is s.loader, _imp.is_frozen(s.name))
print(type(threading.__loader__) is importlib.machinery.SourceFileLoader, threading.__loader__.get_filename("threading") == threading.__file__)
print(threading.__loader__.get_source("threading") == open(threading.__file__).read(), threading.__loader__.get_code("threading").co_name)
try:
    threading.__loader__.get_code("json")
except ImportError as e:
    show(e)
for f in os.path.join, os.makedirs, abc.ABCMeta.register, os._Environ, json.dumps:
    show(f.__name__, inspect.getfile(f))
    try:
        print(len(inspect.getsource(f)) > 100)
    except OSError as e:
        print(e)
for f in lambda: os.environ[3], lambda: json.loads("["), lambda: os.path.join(3, 4):
    try:
        f()
    except Exception as e:
        # the lines of the library are those of one version
        show(re.sub(r"(<frozen .*|/json/.*)line \d+", r"\1line N", "".join(traceback.format_exception(e)[:-1]).replace(__file__, "FILE")))
print(_imp._frozen_module_names())
print(importlib.machinery.FrozenImporter.find_spec("json"), importlib.machinery.FrozenImporter.get_source("os"))
sys.modules.pop("stat")
import stat as again
print(again is stat, again.__spec__.origin, again.S_ISDIR.__module__ == stat.S_ISDIR.__module__)
code = "import os, _imp, abc; print(type(os.__loader__).__name__, os.__spec__.origin == os.__file__, abc.ABC.register.__code__.co_filename == abc.__file__, _imp._frozen_module_names())"
for x in "", "=on", "=off":
    print(subprocess.run([sys.executable, "-X", "frozen_modules" + x, "-c", code], capture_output=True, text=True).stdout)
