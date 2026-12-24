# modules in a new interpreter each
import sys
import _xxsubinterpreters as si

for code in [
    "import warnings; warnings.simplefilter('error')",
    "import warnings; warnings.filterwarnings('ignore')",
    "import atexit; atexit.register(print,'fin')",
    'import codecs; codecs.register(lambda n: None)',
    "import json, re, asyncio, logging, threading; print(re.sub('a','b','aa'), json.dumps([1]))",
    'import signal; print(signal.getsignal(2) is not None)',
    "import csv,io; print(list(csv.reader(io.StringIO('a,b'))))",
    "import contextvars; v=contextvars.ContextVar('v',default=1); print(v.get())",
    'import datetime,pickle; print(pickle.loads(pickle.dumps(datetime.date(2020,1,1))))',
    "import sqlite3; print(sqlite3.connect(':memory:').execute('select 1').fetchall())",
    "import collections, enum, dataclasses, typing; print(collections.Counter('aab'))",
    "def g():\n    d = D()\n    yield 1\nclass D:\n    def __del__(s): print('del')\nx = g(); y = [x]; y.append(y); next(x); del x",
    "import weakref\nclass D: pass\nd = D(); weakref.finalize(d, print, 'finalize')",
    "import warnings\nwarnings.warn('w', DeprecationWarning)\nwith warnings.catch_warnings(record=True) as r:\n    warnings.simplefilter('always'); warnings.warn('seen')\nprint(len(r), r[0].message)",
    'import imghdr',
]:
    i = si.create()
    try:
        si.run_string(i, code + '\nimport sys; sys.stdout.flush()')
    except si.RunFailedError as e:
        print('failed', code[:40], e)
    sys.stdout.flush()
    si.destroy(i)

# the callbacks and the garbage of the collector are those of one interpreter
import gc
seen = []
gc.callbacks.append(lambda phase, info: seen.append(phase))
other = si.create()
si.run_string(other, """if 1:
    import gc
    told = []
    gc.callbacks.append(lambda phase, info: told.append(phase))
    gc.collect()
    print(told, len(gc.callbacks), gc.garbage, flush=True)
""")
print(seen, flush=True)
gc.collect()
si.run_string(other, "print(told, flush=True)")
si.destroy(other)
gc.collect()
print(seen, flush=True)
gc.callbacks.clear()

# the classes that a module makes in C are those of one interpreter
import binascii, struct
binascii.Error.note = "main"
struct.error.other = 1
code = """
import binascii, struct
print(hasattr(binascii.Error, "note"), hasattr(struct.error, "other"), flush=True)
binascii.Error.note = binascii.Error.more = "sub"
"""
si.run_string(i := si.create(), code)
print(binascii.Error.note, hasattr(binascii.Error, "more"), flush=True)
del binascii.Error.note
si.run_string(i, "print(binascii.Error.note, binascii.Error.more, flush=True)")
print(hasattr(binascii.Error, "note"), struct.error.other, flush=True)
si.destroy(i)
print(hasattr(binascii.Error, "note"), hasattr(binascii.Error, "more"), struct.error.other)
