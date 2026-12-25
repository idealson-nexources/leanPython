"""What CPython and LeanPython answer to wrong arguments, for every function and method of the modules in C.

Usage: python3 tests/arguments/compare.py CPYTHON LEANPYTHON [WORD ...]     WORD: only the calls whose line has it

`methods.py special` and `methods.py other` call each method of each type with 0 to 4 plain objects and with a keyword, `functions.py MODULE` each
function of a module. Not a test: 575 of 27,426 answers differ (25 December 2026). Each kind of difference
is printed with its number, CPython's answer, ours, and where.
"""
import collections
import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
MODULES = """builtins _abc _ast _asyncio _bisect _bz2 _codecs _collections _contextvars _csv _ctypes _datetime _decimal _elementtree _functools _hashlib
_blake2 _md5 _sha1 _sha2 _sha3 _imp _io _json _locale _lsprof _lzma _multiprocessing _opcode _operator _pickle _posixshmem _posixsubprocess _queue _random
_signal _socket _sqlite3 _sre _ssl _stat _statistics _string _struct _symtable _thread _tokenize _tracemalloc _typing _uuid _warnings _weakref
_xxsubinterpreters array atexit audioop binascii cmath _crypt errno faulthandler fcntl gc grp itertools marshal math mmap ossaudiodev posix pwd pyexpat
readline resource select spwd syslog termios time unicodedata zlib sys _curses _curses_panel _heapq _dbm _gdbm""".split()


def answers(exe):
    out = {}
    programs = [["methods.py", "special"], ["methods.py", "other"]] + [["functions.py", m] for m in MODULES]
    with tempfile.TemporaryDirectory() as d:
        for name, word in programs:
            try:
                text = subprocess.run([exe, "-W", "ignore", os.path.join(HERE, name), word], cwd=d, timeout=300, stdin=subprocess.DEVNULL,
                                      stdout=subprocess.PIPE, stderr=subprocess.DEVNULL).stdout
            except subprocess.TimeoutExpired as e:
                text = e.stdout or b""
            for line in text.decode(errors="replace").splitlines():
                call, sep, said = line.partition(" -> ")
                if sep:
                    out[call] = said
    return out


def main(cpython, ours, *words):
    a, b = answers(os.path.abspath(cpython)), answers(os.path.abspath(ours))
    kinds = collections.defaultdict(list)
    for call in a.keys() & b.keys():
        if a[call] != b[call] and all(w in call for w in words):
            name = call.split()[1]
            short = [re.sub(r"\d+", "N", re.sub(r"'[^']*'", "'x'", said.replace(name, "F"))) for said in (a[call], b[call])]
            kinds[tuple(short)].append(" ".join(call.split()[:2]))
    for (x, y), where in sorted(kinds.items(), key=lambda k: (-len(k[1]), k[0])):
        print(len(where), "|", x, "|", y, "|", ", ".join(sorted(set(where))))
    print(f"{len(a.keys() & b.keys())} calls, {sum(map(len, kinds.values()))} differ")


main(*sys.argv[1:])
