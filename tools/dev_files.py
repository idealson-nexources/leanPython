"""Make PythonLib/src/_dev: what CPython installs for extension modules (headers, Makefile, python-config, pkg-config files).

usage: python3.12 tools/dev_files.py CPYTHON BUILD [OUT]
       python3.12 tools/dev_files.py --darwin [OUT]
CPYTHON is a source tree of CPython 3.12.16 and BUILD the directory where its `configure --prefix=/usr/local --without-pymalloc` was run: memory comes from malloc.

--darwin makes `files/darwin` and `build_vars_darwin.py` from the installation of the CPython 3.12.16 that runs this program on macOS (Homebrew's, for ARM64).
That one is a framework, with paths and options of its own; what is written is what `configure --prefix=/usr/local --without-pymalloc` gives: no framework, no link-time
optimization, no directory of Homebrew. The headers are the same as on Linux, `pyconfig.h` excepted.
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
    for name in os.listdir(files) if os.path.isdir(files) else ():
        if name != "darwin":
            path = os.path.join(files, name)
            shutil.rmtree(path) if os.path.isdir(path) else os.unlink(path)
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

    write_vars(os.path.join(files, "Makefile"), os.path.join(include, "pyconfig.h"), os.path.join(out, "build_vars.py"))
    write_stamp(out)


def write_vars(makefile, header, target):
    # as `sysconfig._generate_posix_vars` does
    values = {}
    sysconfig._parse_makefile(makefile, values)
    with open(header) as f:
        sysconfig.parse_config_h(f, values)
    values["LDSHARED"] = values["BLDSHARED"]
    # `sys.activate_stack_trampoline` refuses; the header keeps the macro, on which the layout of the internal structures depends
    values["PY_HAVE_PERF_TRAMPOLINE"] = 0
    with open(target, "w") as f:
        f.write("# Made by tools/dev_files.py: the variables of CPython's Makefile and pyconfig.h.\nvalues = ")
        pprint.pprint(values, stream=f, width=200)
    return values


def write_stamp(out):
    files = os.path.join(out, "files")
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


def darwin(out="PythonLib/src/_dev"):
    if sys.platform != "darwin" or sys.version_info[:3] != (3, 12, 16):
        sys.exit("to be run on macOS, by CPython 3.12.16")
    files = os.path.join(out, "files")
    target = os.path.join(files, "darwin")
    os.makedirs(target, exist_ok=True)
    with open(sysconfig.get_makefile_filename()) as f:
        make = f.read()
    with open(sysconfig.get_config_h_filename()) as f:
        header = f.read()
    build = re.search(r"^abs_builddir=\s*(.*)$", make, re.M)[1]

    def put(name, value):
        nonlocal make
        make, n = re.subn(rf"^{name}=([ \t]*).*$", lambda m: f"{name}={m[1]}{value}", make, count=1, flags=re.M)
        assert n == 1, name

    make = make.replace(build, SOURCE)
    for name, value in {
        "srcdir": SOURCE, "prefix": "/usr/local", "datarootdir": "${prefix}/share", "AR": "ar", "DTRACE": "", "DTRACE_HEADERS": "", "DTRACE_OBJS": "", "DFLAGS": "",
        "LINKFORSHARED": "-Wl,-stack_size,1000000  -framework CoreFoundation", "PYTHONFRAMEWORK": "", "PYTHONFRAMEWORKDIR": "no-framework", "PYTHONFRAMEWORKPREFIX": "",
        "PYTHONFRAMEWORKINSTALLDIR": "", "RUNSHARED": "", "LDLIBRARY": "libpython$(VERSION)$(ABIFLAGS).a", "BLDLIBRARY": "$(LDLIBRARY)", "INSTSONAME": "$(LDLIBRARY)",
        "CONFIGURE_LDFLAGS_NODIST": "", "CONFIGURE_LDFLAGS_NOLTO": "", "CONFIG_ARGS": "'--prefix=/usr/local' '--without-pymalloc' '--with-ensurepip=no'",
        # the oldest system for ARM64, as python.org's: what is compiled here runs on every one
        "MACOSX_DEPLOYMENT_TARGET": "11.0",
    }.items():
        put(name, value)
    make = re.sub(r"-flto=thin ?", "", make)
    # directories of Homebrew and of the tools of one machine
    make = re.sub(r"-[IL](/opt/homebrew|/usr/local/(opt|Cellar)|/Library/Developer|/Applications)\S* ?", "", make)
    left = [line for line in make.splitlines() if re.search("homebrew|/private/|/Library/Developer|/Users/", line)]
    assert not left, left
    for name in "WITH_DTRACE", "WITH_NEXT_FRAMEWORK", "WITH_PYMALLOC":
        header = re.sub(rf"^#define {name} 1$", f"/* #undef {name} */", header, flags=re.M)
    header = header.replace('#define _PYTHONFRAMEWORK "Python"', '#define _PYTHONFRAMEWORK ""')
    for name, text in ("Makefile", make), ("pyconfig.h", header):
        with open(os.path.join(target, name), "w") as f:
            f.write(text)
    values = write_vars(os.path.join(target, "Makefile"), os.path.join(target, "pyconfig.h"), os.path.join(out, "build_vars_darwin.py"))

    # the two files that name libraries are those of Linux, with the libraries of macOS
    with open(os.path.join(files, "python-config")) as f:
        script = f.read()
    for a, b in ((" -ldl  $SYSLIBS", " -ldl  -framework CoreFoundation $SYSLIBS"), ('LIBM="-lm"', 'LIBM=""'), ("-x86_64-linux-gnu", "-darwin"),
                 ('BASECFLAGS=" -fno-strict-overflow -Wsign-compare"', f'BASECFLAGS=" {values["BASECFLAGS"]}"')):
        assert a in script, a
        script = script.replace(a, b)
    with open(os.path.join(files, "python.pc")) as f:
        package = f.read().replace("Libs.private: -ldl ", "Libs.private: -ldl  -framework CoreFoundation")
    for name, text in ("python-config", script), ("python.pc", package):
        with open(os.path.join(target, name), "w") as f:
            f.write(text)
    write_stamp(out)


if __name__ == "__main__":
    if sys.argv[1:2] == ["--darwin"]:
        darwin(*sys.argv[2:])
    else:
        main(*sys.argv[1:])
