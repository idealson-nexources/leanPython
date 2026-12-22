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
    os.makedirs(os.path.join(prefix, f"lib/python{version}/site-packages"), exist_ok=True)
    print(f"installed {target}")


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
