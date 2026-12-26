"""Write the docstrings and signatures of CPython's C functions and types to a table.

Usage: python3.12 tools/docs.py LeanPython/VM/docs.txt
"""
import importlib
import sys
import types

MODS = """builtins sys _abc _ast _asyncio _bisect _blake2 _bz2 _codecs _collections _contextvars _crypt _csv _ctypes _curses _curses_panel
_datetime _dbm _decimal _elementtree _functools _gdbm _hashlib _heapq _imp _io
_json _locale _lsprof _lzma _md5 _multibytecodec _multiprocessing _opcode _operator _pickle _posixshmem _posixsubprocess _queue _random _sha1 _sha2 _sha3 _signal _socket _sqlite3 _sre _ssl _stat _statistics
_string _struct _symtable _thread _tokenize _tracemalloc _typing _uuid _warnings _weakref _zoneinfo array atexit binascii audioop cmath errno
faulthandler fcntl gc grp itertools marshal math mmap posix pwd pyexpat readline resource select spwd syslog termios time unicodedata zlib""".split()

out = {}
classes = {}
objects = {}


def add(key, obj, inherited=False):
    objects.setdefault(key, obj)
    doc = getattr(obj, "__doc__", None)
    sig = getattr(obj, "__text_signature__", None)
    if type(obj) is types.GetSetDescriptorType or type(obj) is types.MemberDescriptorType:
        sig = None
    if isinstance(obj, type):
        # a function may have the same name in the module: `_csv.reader`
        classes.setdefault(key, (sig or "", doc if isinstance(doc, str) else ""))
    elif isinstance(doc, str) or sig:
        # \x03: a text, but empty
        out.setdefault(key, (sig or "", doc or "\x03" if isinstance(doc, str) else ""))
    elif inherited:
        # \x04: nothing, and not what the class inherits either
        out.setdefault(key, ("", "\x04"))


def cls(key, c):
    if key + "." in seen:
        return
    seen.add(key + ".")
    add(key, c)
    for n, v in vars(c).items():
        if n in ("__doc__", "__module__") or n == "__qualname__" and isinstance(v, str):
            continue
        if isinstance(v, type):
            continue
        if isinstance(v, (staticmethod, classmethod)):
            v = v.__func__
        add(key + "." + n, v, any(getattr(vars(b).get(n), a, None) for a in ("__doc__", "__text_signature__") for b in c.__mro__[1:]))


seen = set()
for m in MODS:
    try:
        mod = importlib.import_module(m)
    except ImportError as e:
        print("skipped", m, e, file=sys.stderr)
        continue
    out[m] = ("", mod.__doc__ or "")
    for n, v in vars(mod).items():
        if isinstance(v, type):
            if v.__module__ != "builtins" or m == "builtins":
                cls(v.__module__ + "." + v.__qualname__, v)
        elif isinstance(v, types.BuiltinFunctionType):
            add((v.__module__ or m) + "." + v.__qualname__, v)
for c in [types.FunctionType, types.MethodType, types.CodeType, types.FrameType, types.TracebackType, types.GeneratorType, types.CoroutineType,
          types.AsyncGeneratorType, types.BuiltinFunctionType, types.ModuleType, types.MappingProxyType, types.SimpleNamespace, types.CellType,
          types.GenericAlias, types.UnionType, type(None), type(...), type(NotImplemented), types.GetSetDescriptorType, types.MemberDescriptorType,
          types.WrapperDescriptorType, types.MethodWrapperType, types.MethodDescriptorType, types.ClassMethodDescriptorType,
          type({}.keys()), type({}.values()), type({}.items()), type(iter([])), type(iter(())), type(iter({})), type(iter(""))]:
    cls(c.__module__ + "." + c.__qualname__, c)


def written_in_c(c):
    d = vars(c)
    return not ("__dict__" in d or "__weakref__" in d or "__slots__" in d) and all(b is object or written_in_c(b) for b in c.__bases__)


# the types that no module names
known = set()
todo = [object]
while todo:
    for c in type.__subclasses__(todo.pop()):
        if c in known:
            continue
        known.add(c)
        todo.append(c)
        if written_in_c(c) and isinstance(c.__module__, str) and c.__module__.split(".")[0] in MODS + ["re", "hashlib", "functools", "collections", "decimal"]:
            cls(c.__module__ + "." + c.__qualname__, c)
for k, (s, d) in classes.items():
    if k in out:
        out[k + " class"] = (s, d or "\x04")
    elif s or d:
        out[k] = (s, d)
# what this CPython was built without stays as the table has it
try:
    with open(sys.argv[1], encoding="utf-8", errors="surrogateescape") as f:
        old = {k: (s, d) for k, s, d in (e.split("\x02") for e in f.read().split("\x01"))}
except FileNotFoundError:
    old = {}
for k in sorted(old.keys() - out.keys()):
    print("kept", k, file=sys.stderr)
    out[k] = old[k]
with open(sys.argv[1], "w", encoding="utf-8", errors="surrogateescape") as f:
    f.write("\x01".join(f"{k}\x02{s}\x02{d}" for k, (s, d) in sorted(out.items())))
print(len(out), "entries")
