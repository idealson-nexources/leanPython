"""Make PythonLib/src/_dev: what CPython installs for extension modules (headers, Makefile, python-config, pkg-config files).

usage: python3.12 tools/dev_files.py CPYTHON BUILD [OUT]
CPYTHON is a source tree of CPython 3.12.16 and BUILD the directory where its `configure --prefix=/usr/local --without-pymalloc` was run: memory comes from malloc.
"""
import hashlib
import os
import pprint
import re
import shutil
import sys
import sysconfig

SOURCE = "/usr/src/python3.12"


def main(cpython, build, out="PythonLib/src/_dev"):
    cpython = os.path.abspath(cpython)

    def text(path):
        with open(os.path.join(build, path)) as f:
            return f.read().replace(os.path.abspath(build), SOURCE).replace(cpython, SOURCE)

    files = os.path.join(out, "files")
    shutil.rmtree(files, ignore_errors=True)
    include = os.path.join(files, "include")
    for sub in ("", "cpython", "internal"):
        os.makedirs(os.path.join(include, sub))
        for name in sorted(os.listdir(os.path.join(cpython, "Include", sub))):
            if name.endswith(".h"):
                shutil.copyfile(os.path.join(cpython, "Include", sub, name), os.path.join(include, sub, name))
    # `make python-config` turns the references to Makefile variables into shell variables
    config = re.sub(r"\$\(([A-Za-z0-9_]*)\)", r"${\1}", text("Misc/python-config.sh"))
    with open(os.path.join(files, "python-config"), "w") as f:
        f.write(config)
    for name, path in (("include/pyconfig.h", "pyconfig.h"), ("Makefile", "Makefile"),
                       ("python.pc", "Misc/python.pc")):
        with open(os.path.join(files, name), "w") as f:
            f.write(text(path))

    # as `sysconfig._generate_posix_vars` does
    values = {}
    sysconfig._parse_makefile(os.path.join(files, "Makefile"), values)
    with open(os.path.join(include, "pyconfig.h")) as f:
        sysconfig.parse_config_h(f, values)
    values["LDSHARED"] = values["BLDSHARED"]
    # `sys.activate_stack_trampoline` refuses; the header keeps the macro, on which the layout of the internal structures depends
    values["PY_HAVE_PERF_TRAMPOLINE"] = 0
    with open(os.path.join(out, "build_vars.py"), "w") as f:
        f.write("# Made by tools/dev_files.py: the variables of CPython's Makefile and pyconfig.h.\nvalues = ")
        pprint.pprint(values, stream=f, width=200)

    digest = hashlib.sha256()
    for top, dirs, names in os.walk(files):
        dirs.sort()
        for name in sorted(names):
            path = os.path.join(top, name)
            digest.update(os.path.relpath(path, files).encode() + b"\0")
            with open(path, "rb") as f:
                digest.update(f.read())
    with open(os.path.join(out, "stamp.py"), "w") as f:
        f.write(f"# Made by tools/dev_files.py: identifies the contents of `files`.\nstamp = {digest.hexdigest()[:12]!r}\n")


if __name__ == "__main__":
    main(*sys.argv[1:])
