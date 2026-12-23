# compiled files that somebody changed are run as they are
import importlib, importlib.util, marshal, os, py_compile, sys, tempfile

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
