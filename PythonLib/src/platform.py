"""Description of the interpreter; host details come from /proc when available."""
import collections
import sys

uname_result = collections.namedtuple("uname_result", "system node release version machine processor", defaults=("",))


def _read(p):
    try:
        with open(p) as f:
            return f.read().strip()
    except OSError:
        return ""


def python_version():
    return ".".join(map(str, sys.version_info[:3]))


python_version_tuple = lambda: tuple(python_version().split("."))
python_implementation = lambda: "LeanPython"
python_compiler = lambda: "Lean"
system = lambda: {"linux": "Linux", "darwin": "Darwin", "win32": "Windows"}.get(sys.platform, sys.platform)
node = lambda: _read("/proc/sys/kernel/hostname")
release = lambda: _read("/proc/sys/kernel/osrelease")
version = lambda: _read("/proc/sys/kernel/version")
machine = lambda: _read("/proc/sys/kernel/arch")
processor = lambda: ""


def uname():
    return uname_result(system(), node(), release(), version(), machine())


def platform(aliased=False, terse=False):
    return "-".join(x for x in (system(), release(), "" if terse else machine()) if x)


def architecture(*a):
    return ("64bit", "")
