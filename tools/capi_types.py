"""Adds to LeanPython/VM/Capi/types.txt the types of CPython 3.12's C modules that it lacks.

usage: python3.12 capi_types.py [--check] LeanPython/VM/Capi/types.txt
A line: symbol of the type or `-`, its full name, tp_name, name of the base, tp_flags, tp_basicsize, tp_itemsize, tp_dictoffset, tp_weaklistoffset,
tp_vectorcall_offset, has it a tp_vectorcall, the slots that differ from those of the base (`-`: the base has one, the type does not),
and for a heap type that has an `ht_module` the name of that module."""
import ctypes
import importlib
import os
import re
import sys
import types

table = re.findall(r'\("(\w+)", (\d+), (\d+)\)', open(os.path.join(os.path.dirname(__file__), "../LeanPython/VM/Capi/SlotTable.lean")).read())
skipped = {"tp_base", "tp_bases", "tp_doc", "tp_methods", "tp_members", "tp_getset", "tp_del", "tp_getattr", "tp_setattr", "tp_finalize"}
slots = sorted((n, int(o), int(g)) for n, o, g in table if n not in skipped and n != "tp_free") + [("tp_free", 320, 0)]
MODULES = """mmap array _ctypes zlib _bz2 _lzma _socket _ssl select unicodedata _csv _json _struct _pickle _random _sqlite3 _decimal _datetime _elementtree
pyexpat _curses _curses_panel _hashlib _md5 _sha1 _sha2 _sha3 _blake2 _asyncio _queue _heapq _bisect termios resource fcntl grp pwd _lsprof _zoneinfo
_tkinter _dbm readline _multiprocessing _posixsubprocess _contextvars _uuid _crypt syslog audioop _multibytecodec _io _sre _thread _weakref _abc
_collections _functools _operator _symtable _tokenize _typing posix itertools _ast time marshal""".split()


def word(t, off, kind=ctypes.c_ssize_t): return kind.from_address(id(t) + off).value
def slot(t, off, group):
    if not group: return word(t, off)
    p = word(t, group)
    return ctypes.c_ssize_t.from_address(p + off).value if p else 0
def line(t):
    b = t.__base__
    out = []
    for n, o, g in slots:
        x, y = slot(t, o, g), slot(b, o, g)
        if x != y: out.append(n if x else "-" + n)
    # but for the version tag, which comes and goes
    return "|".join(map(str, ["-", f"{t.__module__}.{t.__qualname__}", ctypes.string_at(word(t, 24)).decode(), b.__name__, t.__flags__ & ~(1 << 19),
                              t.__basicsize__, t.__itemsize__, t.__dictoffset__, t.__weakrefoffset__, word(t, 56), bool(word(t, 400)), " ".join(out), *owner(t)]))
def owner(t):
    p = word(t, 888) if t.__flags__ & 1 << 9 else 0
    return [ctypes.cast(p, ctypes.py_object).value.__name__] if p else []


check, path = "--check" in sys.argv, sys.argv[-1]
have = {l.split("|")[1]: l for l in open(path).read().split("\n") if l.count("|") > 5}
new = {}
mods = []
for m in MODULES:
    try: m = importlib.import_module(m)
    except ImportError: continue
    mods.append(m)
# the last ones are not in their module: only their objects lead to them
for m in [*mods, types.SimpleNamespace(**{t.__qualname__: t for t in object.__subclasses__() if t.__module__ in {*MODULES, "sqlite3"} and t.__module__ != "_ctypes"})]:
    for t in list(vars(m).values()):
        # those of classes made by a call (exceptions, `structseq`) too
        if isinstance(t, type):
            l = line(t); n = l.split("|")[1]
            if n not in have: new[n] = l
            elif check and [x for x in have[n].split("|")[2:] if x] != [x for x in l.split("|")[2:] if x]: print(have[n], l, sep="\n", end="\n\n")
if check: print(len(new), "missing")
else:
    with open(path, "a") as f: f.write("".join(l + "\n" for _, l in sorted(new.items())))
