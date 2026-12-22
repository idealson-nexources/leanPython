"""python -m _dev config OPTIONS     what `python3.12-config` prints
python -m _dev install PREFIX     install the interpreter with the files for extension modules
python -m _dev prefix             where these files are"""
import os
import shutil
import sys

import _dev


def install(prefix):
    prefix = os.path.abspath(prefix)
    bin = os.path.join(prefix, "bin")
    os.makedirs(bin, exist_ok=True)
    version = "%d.%d" % sys.version_info[:2]
    target = os.path.join(bin, f"python{version}")
    source = os.path.realpath(sys._base_executable)
    if not (os.path.exists(target) and os.path.samefile(source, target)):
        # a program that is running cannot be written to
        shutil.copy2(source, target + ".new")
        os.replace(target + ".new", target)
    for name in ("python3", "leanPython"):
        name = os.path.join(bin, name)
        if os.path.lexists(name):
            os.unlink(name)
        os.symlink(f"python{version}", name)
    _dev.write(prefix)
    libraries = os.path.join(os.path.dirname(source), "../lib/embed")
    if os.path.isdir(libraries):
        install_libraries(libraries, prefix)
    os.makedirs(os.path.join(prefix, f"lib/python{version}/site-packages"), exist_ok=True)
    print(f"installed {target}")


def install_libraries(source, prefix):
    """The shared and static libpython that `tools/libpython.py` makes, if it did."""
    version = "%d.%d" % sys.version_info[:2]
    lib = os.path.join(prefix, "lib")
    config = os.path.join(prefix, _dev._CONFIG)

    def put(name, directory):
        target = os.path.join(directory, name)
        shutil.copy2(os.path.join(source, name), target + ".new", follow_symlinks=False)
        os.replace(target + ".new", target)
        print(f"installed {target}")

    for name in os.listdir(source):
        put(name, config if name.endswith(".a") else lib)
    # programs are linked with the shared one
    for name in (f"bin/python{version}-config", f"{_dev._CONFIG}/python-config"):
        name = os.path.join(prefix, name)
        with open(name) as f:
            script = f.read()
        with open(name, "w") as f:
            f.write(script.replace('PY_ENABLE_SHARED="0"', 'PY_ENABLE_SHARED="1"'))
    pkgconfig = os.path.join(lib, "pkgconfig")
    with open(os.path.join(pkgconfig, f"python-{version}.pc")) as f:
        text = f.read()
    with open(os.path.join(pkgconfig, f"python-{version}-embed.pc"), "w") as f:
        for line in text.splitlines():
            if line.startswith("Description:"):
                line = "Description: Embed Python into an application"
            elif line.startswith("Libs:"):
                line = f"Libs: -L${{libdir}} -lpython{version}"
            print(line, file=f)
    link = os.path.join(pkgconfig, "python3-embed.pc")
    if os.path.lexists(link):
        os.unlink(link)
    os.symlink(f"python-{version}-embed.pc", link)


def main(args):
    match args:
        case ["config", *options]:
            script = os.path.join(_dev.prefix(), "bin/python%d.%d-config" % sys.version_info[:2])
            os.execv("/bin/sh", ["sh", script, *options])
        case ["install", prefix]:
            install(prefix)
        case ["prefix"]:
            print(_dev.prefix())
        case _:
            sys.exit(__doc__)


main(sys.argv[1:])
