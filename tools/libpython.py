#!/usr/bin/env python3
"""Build libpython3.12.so and libpython3.12.a, for programs that embed the interpreter.

    tools/libpython.py [DIRECTORY]      default .lake/build/lib/embed, where `python -m _dev install` finds them

The shared library uses Lean's own (libleanshared.so), which is put next to it. The static one holds the members of
Lean's archives that the interpreter needs. Requires `ar` and `ld` (binutils).

On macOS: libpython3.12.dylib alone, with Lean's libleanshared.dylib."""
import os, re, shutil, subprocess, sys, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else f"{ROOT}/.lake/build/lib/embed")
MAC = sys.platform == "darwin"
NAME = "libpython3.12.dylib" if MAC else "libpython3.12.so.1.0"


def run(*args):
    return subprocess.run(args, check=True, text=True, stdout=subprocess.PIPE, cwd=ROOT).stdout


def members(path):
    """Names and contents of an archive; names may come several times."""
    data = open(path, "rb").read()
    names, at = b"", 8
    while at + 60 <= len(data):
        name, size = data[at:at + 16].rstrip(), int(data[at + 48:at + 58])
        body = data[at + 60:at + 60 + size]
        at += 60 + size + size % 2
        if name == b"//":
            names = body
        elif name not in (b"/", b"/SYM64/"):
            name = names[int(name[1:]):].split(b"/\n")[0] if name[:1] == b"/" else name.rstrip(b"/")
            yield name.decode(), body


def static(objects, lean):
    # what the linker takes from Lean's archives
    libs = "-lleancpp -lLean -lStd -lInit -lleanrt -lcadical".split()
    trace = run(f"{lean}/bin/ld.lld", "-r", "-t", "-o", "/dev/null", *objects, f"-L{lean}/lib/lean", f"-L{lean}/lib",
                "--start-group", *libs, "--end-group", *"-lc++ -lc++abi -lgmp -lunwind -luv -lssl -lcrypto".split())
    used = {}
    for path, name in re.findall(r"^(.*\.a)\((.*)\)$", trace, re.M):
        used.setdefault(path, set()).add(name)
    with tempfile.TemporaryDirectory(dir=OUT) as tmp:
        # the runtime of Lean starts in the first object: whoever starts Python has to get it
        first, files = [], []
        for path in objects:
            text = run("nm", path)
            (first if re.search(r" T (PyLean_load|Py_Initialize)$", text, re.M) else files).append(path)
        run("ld", "-r", "-o", f"{tmp}/python.o", *first)
        files.insert(0, f"{tmp}/python.o")
        for path, names in used.items():
            for i, (name, body) in enumerate(members(path)):
                if name in names:
                    files.append(f"{tmp}/{os.path.basename(path)[3:-2]}-{i}.o")
                    with open(files[-1], "wb") as f:
                        f.write(body)
        with open(f"{tmp}/list", "w") as f:
            f.write("\n".join(files))
        run("ar", "crs", f"{tmp}/lib.a", f"@{tmp}/list")
        os.replace(f"{tmp}/lib.a", f"{OUT}/libpython3.12.a")


def main():
    subprocess.run(["lake", "build", "libpython"], check=True, cwd=ROOT)
    lean = run("lean", "--print-prefix").strip()
    os.makedirs(OUT, exist_ok=True)
    for source in f"{ROOT}/.lake/build/bin/{NAME}", f"{lean}/lib/lean/libleanshared.{'dylib' if MAC else 'so'}":
        target = f"{OUT}/{os.path.basename(source)}"
        if os.path.lexists(target):
            os.remove(target)
        shutil.copy(source, target)
    if MAC:
        return listing()
    if not os.path.lexists(f"{OUT}/libpython3.12.so"):
        os.symlink(NAME, f"{OUT}/libpython3.12.so")
    arguments = re.findall(r'"([^"\n]*)"', open(f"{ROOT}/.lake/build/bin/{NAME}.rsp").read())
    # Lake names them `.c.o` with its artifact cache, `.c.o.export` without
    static([a for a in arguments if a.endswith((".o", ".o.export"))], lean)
    listing()


def listing():
    for name in sorted(os.listdir(OUT)):
        print(f"{os.path.getsize(f'{OUT}/{name}') >> 20:5} MB {OUT}/{name}")


main()
