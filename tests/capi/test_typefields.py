"""The fields of the types of all built-in classes: macros and inline functions of the headers read them without a test."""
import importlib
import sys
import typefields

for n in """_asyncio _blake2 _bz2 _collections _contextvars _csv _ctypes _elementtree _functools _hashlib _io _json _lsprof _lzma _md5 _multiprocessing _operator _pickle _queue _random _sha1 _sha2 _sha3 _socket _sqlite3 _sre
        _ssl _struct _thread array ctypes grp itertools mmap posix pwd pyexpat re resource select termios time types unicodedata zlib datetime decimal weakref""".split():
    importlib.import_module(n)
seen = {}


def go(c):
    if c not in seen:
        seen[c] = c.__module__ + "." + c.__qualname__
        for s in type.__subclasses__(c): go(s)


go(object)
for m in list(sys.modules.values()):
    for c in list(vars(m).values()):
        if isinstance(c, type): go(c)
# Classes that only one of the two interpreters has: CPython's own helpers, and what is written in Python or in C in the other.
lone = set("""Token.MISSING _ctypes.DictRemover _ctypes.StructParam_Type _pickle.Pdata _thread._localdummy builtins.StgDict builtins.fieldnameiterator
        builtins.formatteriterator builtins.generic_alias_iterator builtins.hamt builtins.hamt_array_node builtins.hamt_bitmap_node
        builtins.hamt_collision_node builtins.items builtins.keys builtins.values functools._lru_list_elem sys.legacy_event_handler
        _contextvars._token_missing _ctypes.HeldReference _curses.error _curses.window _curses_panel.error _curses_panel.panel _dbm.dbm _dbm.error
        _gdbm.error _gdbm.gdbm _io._BufferedIOMixin _multibytecodec.MultibyteCodec _multibytecodec.MultibyteIncrementalDecoder
        _multibytecodec.MultibyteIncrementalEncoder _multibytecodec.MultibyteStreamReader _multibytecodec.MultibyteStreamWriter _tkinter.TclError
        _tkinter.Tcl_Obj _tkinter.tkapp _tkinter.tktimertoken _xxinterpchannels.ChannelClosedError _xxinterpchannels.ChannelEmptyError
        _xxinterpchannels.ChannelError _xxinterpchannels.ChannelID _xxinterpchannels.ChannelNotEmptyError _xxinterpchannels.ChannelNotFoundError
        _xxsubinterpreters.RunFailedError audioop.error builtins.callable_iterator_ builtins.codeextra curses.ncurses_version
        ossaudiodev.OSSAudioError ossaudiodev.oss_audio_device ossaudiodev.oss_mixer_device select.kevent select.kqueue spwd.struct_spwd
        xxsubtype.spamdict xxsubtype.spamlist""".split())
if sys.platform == "darwin": lone |= {"posix.sched_param", "posix.waitid_result", "select.epoll"}  # in no module there, but made
# Known limits, in the README of the C API
differ = {"flags", "tp_doc", "tp_methods", "tp_members", "tp_getset", "tp_dict", "tp_dictoffset", "tp_weaklistoffset", "tp_subclasses", "tp_weaklist", "tp_cache",
          "tp_vectorcall", "am_send", "tp_is_gc", "tp_clear", "ht_cached_keys"}
known = {("builtins.builtin_method", "tp_call"), ("sqlite3.Connection", "tp_finalize")}
lines = []
for name, c in sorted(((n, c) for c, n in seen.items() if n not in lone), key=lambda x: x[0]):
    # not those of modules written in Python
    m = sys.modules.get(c.__module__)
    if c.__flags__ & 0x200 and not c.__flags__ & 0x100 and (getattr(m, "__file__", None) or "").endswith((".py", ".pyc")) or getattr(getattr(m, "__spec__", None), "origin", "") == "frozen": continue
    d = typefields.fields(c)
    lines.append(" ".join([name, *(k if v == 1 else f"{k}={v}" for k, v in sorted(d.items()) if v != 0 and k not in differ and (name, k) not in known)]))
print(*dict.fromkeys(lines), sep="\n")
