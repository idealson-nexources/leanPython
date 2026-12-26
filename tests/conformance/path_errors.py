# What a path that cannot be one says; no cache is made in a home that does not exist.
import io, os, subprocess, sys, tempfile


class Named:
    def __init__(self, name): self.name = name
    def __fspath__(self): return self.name


def attempt(f, *a):
    try:
        print(f.__name__, "gives", f(*a))
    except (ValueError, TypeError) as e:
        print(f.__name__, type(e).__name__, str(e), ascii(e.args))


for f in os.lstat, os.stat, open, io.FileIO, os.listdir, os.mkdir, os.readlink, os.path.exists, os.unlink, os.chdir, os.system, os.unsetenv, os.fsencode:
    for p in "/\udfff", "/\0", b"/\0", Named("/\0"), Named(b"/\0"), Named(1), 1.5:
        if f is os.path.exists or p != 1.5 or f is not os.chdir:
            attempt(f, p)
attempt(os.putenv, "a", "b\0")
attempt(os.putenv, "a\0", 1)
attempt(os.execv, sys.executable, ["a", "b\0"])
e = UnicodeEncodeError("utf-8", "a\udfff", 1, 2, "no")
print(e, e.object == "a\udfff", e.start, e.end, e.reason)

with tempfile.TemporaryDirectory() as d:
    home = os.path.join(d, "none", "home")
    env = {k: v for k, v in os.environ.items() if k not in ("XDG_CACHE_HOME", "LEANPYTHON_CACHE")}
    program = "import sysconfig, json, os; print(json.loads('[1]'), os.path.exists(os.path.expanduser('~')))"
    print(subprocess.run([sys.executable, "-c", program], env=env | {"HOME": home}, capture_output=True, text=True).stdout, os.listdir(d))
