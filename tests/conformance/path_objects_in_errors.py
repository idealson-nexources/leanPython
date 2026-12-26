# What an OSError and an audit event name when a function of os is given a path object: what __fspath__ gave, not the object.
import os, sys, pathlib, io, tempfile, shutil
d = tempfile.mkdtemp(); os.chdir(d)
log = []
sys.addaudithook(lambda n, a: log.append((n, a)) if on and n.startswith(("os.", "open", "shutil")) else None); on = False
P = pathlib.Path
class F:
    def __init__(s, x): s.x = x
    def __fspath__(s): return s.x
    def __repr__(s): return f"F({s.x!r})"
calls = {
 "stat": 1, "lstat": 1, "listdir": 1, "scandir": 1, "chdir": 1, "rmdir": 1, "remove": 1, "unlink": 1, "readlink": 1, "statvfs": 1, "utime": 1, 
}
def show(name, f):
    global on
    log.clear(); on = True
    try: r = f()
    except Exception as e: on = False; r = type(e).__name__, e.args, getattr(e, "filename", 0), getattr(e, "filename2", 0)
    on = False
    if hasattr(r, "close"): r.close(); r = "closed"
    print(name, r, *log)
for x in (P("no/pe"), F(b"no/pe"), "no/pe", b"no/pe"):
    for n in calls: show(n, lambda: getattr(os, n)(x))
    for n, a in [("mkdir", ()), ("chmod", (0o600,)), ("lchown", (0, 0)), ("chown", (0, 0)), ("truncate", (3,)), 
                 ("open", (os.O_RDONLY,)), ("pathconf", ("PC_NAME_MAX",)), ("execv", (["a"],)), ("execve", (["a"], {})), ("access", (0,)), ("rename", (x,)), ("replace", ("b",)), ("link", (x,)), ("symlink", (F("no/q"),))]:
        show(n, lambda: getattr(os, n)(x, *a))
    for n in "exists isfile getsize getmtime realpath abspath islink".split(): show("path." + n, lambda: getattr(os.path, n)(x) if n not in ("realpath", "abspath") else None)
    show("posix_spawn", lambda: os.posix_spawn(x, ["a"], {}))
    show("open()", lambda: open(x)); show("FileIO", lambda: io.FileIO(x)); show("io.open_code", lambda: io.open_code(x))
    show("makedirs", lambda: os.makedirs(x, exist_ok=True) or os.removedirs(x)); show("walk", lambda: list(os.walk(x)))
    show("copyfile", lambda: shutil.copyfile(x, "z")); show("rmtree", lambda: shutil.rmtree(x)); show("symlink", lambda: os.symlink("a", x))
open("f", "w").close()
f = open(P("f")); print(f.name, f.buffer.name, f.buffer.raw.name); f.close()
f = io.FileIO(P("f")); print(f.name, repr(f)); f.close()
e = next(os.scandir(P("."))); print(e, e.path)
os.chdir("/"); shutil.rmtree(d)
