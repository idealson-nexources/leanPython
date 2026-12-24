# What CPython loads before the program starts can be used when the program replaces `sys.path`.
import sys

sys.path[:] = ["/nowhere"]
sys.path_importer_cache.clear()
import codecs

for name in "latin-1", "utf-16", "cp1252", "hex", "rot13", "ascii":
    print(codecs.lookup(name).name)
import encodings, zipimport

print(encodings.__spec__.name, encodings.__name__, encodings.normalize_encoding("a b"), type(encodings.__spec__).__name__)
print(encodings.latin_1.__spec__.parent, sys.modules["encodings.latin_1"] is encodings.latin_1)
print("é".encode("cp1252"), b"\xe9".decode("latin-1"))
try: import json
except ImportError as e: print(e)
try: 1 / 0
except ZeroDivisionError as e: print(repr(e))
