# compiled files that somebody changed are run as they are
import importlib, importlib.util, marshal, os, py_compile, subprocess, sys, tempfile

folder = tempfile.mkdtemp()
os.chdir(folder)
sys.path.insert(0, folder)


def write(name, text):
    with open(name + ".py", "w", newline="") as file:
        file.write(text)
    os.utime(name + ".py", (1000000000, 1000000000))


def result(name):
    sys.modules.pop(name, None)
    importlib.invalidate_caches()
    return importlib.import_module(name).f()


for mode in py_compile.PycInvalidationMode:
    name = "m_" + mode.name.lower()
    write(name, 'def f(): return "original"\n')
    path = py_compile.compile(name + ".py", invalidation_mode=mode)
    with open(path, "rb") as file:
        data = file.read()
    print(mode.name, result(name), result(name))
    with open(path, "wb") as file:
        file.write(data.replace(b"original", b"MODIFIED"))
    print("changed", result(name), result(name))
    with open(path, "wb") as file:
        file.write(data)
    print("back", result(name))
    with open(path, "wb") as file:
        file.write(data[:16] + marshal.dumps(compile('def f(): return "other"', name + ".py", "exec")))
    print("made", result(name))

    # a source changed without a trace: same time, same length
    write(name, 'def f(): return "ORIGINAL"\n')
    with open(path, "wb") as file:
        file.write(data)
    print("source changed", result(name))
    py_compile.compile(name + ".py", invalidation_mode=mode)
    print("compiled again", result(name))

# written by the import itself
write("n", 'def f(): return "original"\n')
print(result("n"), result("n"))
path = importlib.util.cache_from_source("n.py")
with open(path, "rb") as file:
    data = file.read()
with open(path, "wb") as file:
    file.write(data.replace(b"original", b"MODIFIED"))
print(result("n"), result("n"))
os.remove(path)
print(result("n"), result("n"))


# in other processes, where the import system may not have been started in full
def other(name, *options):
    done = subprocess.run([sys.executable, *options, "-c", f"import {name}; print({name}.f())"], capture_output=True, text=True)
    return done.stdout.strip() or done.stderr


def all_ways(name):
    return [other(name), other(name, "-B"), other(name), result(name)]


for writer in "py_compile", "import", "importlib":
    name = "p_" + writer
    write(name, 'def f(): return "original"\n')
    path = importlib.util.cache_from_source(name + ".py")
    if writer == "py_compile":
        py_compile.compile(name + ".py")
    elif writer == "import":
        other(name)
    else:
        result(name)
    with open(path, "rb") as file:
        data = file.read()
    print(writer, all_ways(name))
    with open(path, "wb") as file:
        file.write(data.replace(b"original", b"MODIFIED"))
    print("changed", all_ways(name))
    with open(path, "wb") as file:
        file.write(data)
    print("back", all_ways(name))
    write(name, 'def f(): return "ORIGINAL"\n')
    print("source changed", all_ways(name))
    os.remove(path)
    print("no compiled file", other(name, "-B"), other(name), os.path.exists(path))
    with open(path, "wb") as file:
        file.write(b"")
    print("empty", all_ways(name))

# what warns when it is compiled
write("w", 'def f(): return "\\d" is 1\n')
for options in (), (), ("-B",):
    done = subprocess.run([sys.executable, *options, "-c", "import w; print(w.f())"], capture_output=True, text=True)
    print(done.stdout.strip(), done.stderr.count("Warning"))

# files that are the same at several levels
import compileall
os.mkdir("levels")
for name, text in ("plain", "x = 1\n"), ("asserts", "x = 1\nassert x\n"), ("doc", '"""Text."""\n'), ("both", '"""Text."""\nassert True\n'):
    write("levels/" + name, text)
compileall.compile_dir("levels", quiet=1, optimize=(0, 1, 2), hardlink_dupes=True)
for name in "plain", "asserts", "doc", "both":
    files = [importlib.util.cache_from_source(f"levels/{name}.py", optimization=level) for level in ("", 1, 2)]
    print(name, os.path.samefile(files[0], files[1]), os.path.samefile(files[1], files[2]))

# a module read from its compiled file alone, without the cache of the interpreter
write("frames", "import sys\ndef caller(): return sys._getframe(1).f_code\nclass C: code = caller()\ncode = caller()\nprint(code.co_name, C.code.co_name)\ndef wrong(): return [1][0] + None\n")
for cache in None, "", "":
    environment = {k: v for k, v in os.environ.items() if k != "LEANPYTHON_CACHE"} | ({} if cache is None else {"LEANPYTHON_CACHE": cache})
    done = subprocess.run([sys.executable, "-c", "import frames, sys, traceback; print(frames.code is frames.C.code)\ntry: frames.wrong()\nexcept TypeError: print(*traceback.format_exc().splitlines()[-3:], sep='\\n')"], capture_output=True, text=True, env=environment)
    print(done.stdout, done.stderr)
