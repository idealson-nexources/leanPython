"""Interpreter state."""
import _os
from _tools import caller_globals as _cg

version_info = None
version = "3.12.0 (LeanPython)"
maxsize = 9223372036854775807
maxunicode = 1114111
byteorder = "little"
platform = "linux"
executable = "leanPython"
prefix = base_prefix = exec_prefix = "/usr"
hexversion = 0x030C00F0
api_version = 1013
copyright = ""
dont_write_bytecode = True
warnoptions = []
orig_argv = argv
builtin_module_names = ()
meta_path = []
path_hooks = []
float_repr_style = "short"


class _Std:
    """Standard stream."""
    encoding = "utf-8"
    errors = "strict"
    newlines = None
    closed = False
    line_buffering = True

    def __init__(self, fd):
        self._fd = fd
        self.name = ("<stdin>", "<stdout>", "<stderr>")[fd]
        self.mode = "r" if fd == 0 else "w"
        self.buffer = _Raw(fd)

    def write(self, s):
        if not isinstance(s, str):
            raise TypeError(f"write() argument must be str, not {type(s).__name__}")
        _os.write_fd(self._fd, s)
        return len(s)

    def writelines(self, lines):
        for l in lines:
            self.write(l)

    def flush(self):
        if self._fd == 1:
            _os.flush()

    def readline(self, size=-1):
        return _os.readline()

    def read(self, size=-1):
        out = []
        while l := _os.readline():
            out.append(l)
        return "".join(out)

    def readlines(self):
        return list(self)

    def __iter__(self):
        while l := _os.readline():
            yield l

    def fileno(self):
        return self._fd

    def isatty(self):
        return False

    def readable(self):
        return self._fd == 0

    def writable(self):
        return self._fd != 0

    def close(self):
        pass

    def reconfigure(self, **kw):
        pass

    def __repr__(self):
        return f"<_io.TextIOWrapper name={self.name!r} mode={self.mode!r} encoding='utf-8'>"


class _Raw:
    def __init__(self, fd):
        self._fd = fd

    def write(self, b):
        if self._fd == 1:
            _os.write_raw(bytes(b))
        else:
            _os.write_fd(self._fd, bytes(b).decode("utf-8", "replace"))
        return len(b)

    def read(self, n=-1):
        out = []
        while l := _os.readline():
            out.append(l)
        return "".join(out).encode()

    def flush(self):
        _os.flush()


stdin = __stdin__ = _Std(0)
stdout = __stdout__ = _Std(1)
stderr = __stderr__ = _Std(2)
_register_stdout(stdout)


class _Info(tuple):
    def __new__(cls, names, vals):
        self = tuple.__new__(cls, vals)
        self.__dict__.update(zip(names, vals))
        return self


version_info = _Info(("major", "minor", "micro", "releaselevel", "serial"), (3, 12, 0, "final", 0))


class _NS:
    def __init__(self, **kw):
        self.__dict__.update(kw)


implementation = _NS(name="leanpython", version=version_info, hexversion=hexversion, cache_tag=None)
float_info = _NS(max=1.7976931348623157e+308, min=2.2250738585072014e-308, epsilon=2.220446049250313e-16, dig=15, mant_dig=53, max_exp=1024,
                 min_exp=-1021, max_10_exp=308, min_10_exp=-307, radix=2, rounds=1)
int_info = _NS(bits_per_digit=30, sizeof_digit=4, default_max_str_digits=4300, str_digits_check_threshold=640)
hash_info = _NS(width=64, modulus=2305843009213693951, inf=314159, nan=0, imag=1000003, algorithm="siphash13")
flags = _NS(debug=0, inspect=0, interactive=0, optimize=0, verbose=0, utf8_mode=1, dev_mode=False)


def excepthook(tp, value, tb):
    from _tools import format_exception
    stderr.write(format_exception(value))


__excepthook__ = excepthook


def getfilesystemencoding():
    return "utf-8"


def getdefaultencoding():
    return "utf-8"


def set_int_max_str_digits(n):
    pass


def get_int_max_str_digits():
    return 4300


def _is_gil_enabled():
    return True


def settrace(f):
    pass


def gettrace():
    return None


setprofile = settrace


def displayhook(value):
    import builtins
    if value is None:
        return
    builtins._ = None
    stdout.write(repr(value) + "\n")
    builtins._ = value


__displayhook__ = displayhook


def is_finalizing():
    return False


def _caller_module():
    return _cg(2).get("__name__", "__main__")


def _getframe(depth=0):
    from _tools import frame, new_frame
    fs = []
    n = depth + 1
    while (x := frame(n)) is not None:
        fs.append(x)
        n += 1
    if not fs:
        raise ValueError("call stack is not deep enough")
    r = None
    for g, name, file, line, loc in reversed(fs):
        r = new_frame(name, file, line, g, loc, r)
    return r
