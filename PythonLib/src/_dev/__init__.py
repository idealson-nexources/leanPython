"""What is needed to compile extension modules: headers, build variables, python-config.

A compiler needs real files. They are looked for in the prefix of the interpreter, where
`python -m _dev install PREFIX` puts them; otherwise they are written, once, to a cache directory
laid out like a prefix. Importing `_sysconfigdata_*`, which `sysconfig` does, calls `build_time_vars`.
"""
import os
import sys

from .stamp import stamp

_VERSION = "%d.%d" % sys.version_info[:2]
_PREFIX = "/usr/local"  # the one `build_vars` was made with
_CONFIG = f"lib/python{_VERSION}/config-{_VERSION}-{sys.implementation._multiarch}"


# macOS has a Makefile, a `pyconfig.h` and scripts of its own
_DARWIN = sys.platform == "darwin"


def _suffix():
    import _imp
    suffixes = _imp.extension_suffixes()
    impl = sys.implementation
    return suffixes[0] if suffixes else f".{impl.cache_tag}-{impl._multiarch}.so"


def _localize(text, prefix):
    """The text of a generated file, for this prefix and this interpreter."""
    return (text.replace(_PREFIX, prefix)
            .replace(".cpython-312-x86_64-linux-gnu.so", _suffix())
            .replace("cpython-312-x86_64-linux-gnu", _suffix()[1:-3])
            .replace(".cpython-312-darwin.so", _suffix()).replace("cpython-312-darwin", _suffix()[1:-3]))


def write(prefix, final=None):
    """Write the files below `prefix`; they will be used from `final`."""
    final = final or prefix
    source = os.path.join(os.path.dirname(__file__), "files")
    include = f"include/python{_VERSION}"
    own = "darwin/" if _DARWIN else ""

    def copy(name, target, *, mode=0o644, local=False):
        with open(os.path.join(source, name), "rb") as f:
            data = f.read()
        if local:
            data = _localize(data.decode(), final).encode()
        target = os.path.join(prefix, target)
        os.makedirs(os.path.dirname(target), exist_ok=True)
        # never through a link: the target may be one
        if os.path.lexists(target):
            os.unlink(target)
        with open(target, "wb") as f:
            f.write(data)
        os.chmod(target, mode)

    def link(target, name):
        name = os.path.join(prefix, name)
        if os.path.lexists(name):
            os.unlink(name)
        os.symlink(target, name)

    for sub in ("", "cpython", "internal"):
        for name in os.listdir(os.path.join(source, "include", sub)):
            if name.endswith(".h"):
                copy(os.path.join("include", sub, name), os.path.join(include, sub, name))
    if _DARWIN:
        copy("darwin/pyconfig.h", os.path.join(include, "pyconfig.h"))
    copy(own + "Makefile", f"{_CONFIG}/Makefile", local=True)
    # the script finds its prefix itself
    with open(os.path.join(source, own + "python-config")) as f:
        script = f.read().replace(".cpython-312-x86_64-linux-gnu.so", _suffix()).replace(".cpython-312-darwin.so", _suffix())
    for name in (f"{_CONFIG}/python-config", f"bin/python{_VERSION}-config"):
        target = os.path.join(prefix, name)
        os.makedirs(os.path.dirname(target), exist_ok=True)
        if os.path.lexists(target):
            os.unlink(target)
        with open(target, "w") as f:
            f.write(script)
        os.chmod(target, 0o755)
    link(f"python{_VERSION}-config", "bin/python3-config")
    copy(own + "python.pc", f"lib/pkgconfig/python-{_VERSION}.pc", local=True)
    link(f"python-{_VERSION}.pc", "lib/pkgconfig/python3.pc")


def _is_ours(prefix):
    """Does the prefix hold the headers of this version?"""
    try:
        with open(os.path.join(prefix, f"include/python{_VERSION}/patchlevel.h")) as f:
            return f' "{sys.version.split()[0]}"\n' in f.read()
    except OSError:
        return False


def _is_whole(prefix):
    """Are the files still there? What cleans caches takes old files away and may leave their directories."""
    return all(os.path.isfile(os.path.join(prefix, name))
               for name in (f"include/python{_VERSION}/Python.h", f"include/python{_VERSION}/pyconfig.h", f"{_CONFIG}/Makefile"))


def _cache():
    """The cache directory, written if it is not there; None if that is not possible."""
    home = os.environ.get("XDG_CACHE_HOME") or os.path.join(os.path.expanduser("~"), ".cache")
    name = f"{_VERSION}-{stamp}{_suffix()[:-3]}"
    if os.path.isabs(home):
        final = os.path.join(home, "leanpython", name)
        if _is_whole(final):
            return final
        temporary = f"{final}.{os.getpid()}"
        try:
            os.makedirs(temporary, 0o755)
            write(temporary, final)
            try:
                os.rename(temporary, final)
            except OSError:
                # another process was faster, or a part of it is still there
                if not _is_whole(final):
                    os.rename(final, temporary + ".old")
                    os.rename(temporary, final)
                _remove(temporary)
                _remove(temporary + ".old")
            return final
        except OSError:
            _remove(temporary)
    return None


def _remove(path):
    import shutil
    shutil.rmtree(path, ignore_errors=True)


def prefix():
    """Directory below which the headers are, `sys.base_prefix` when they cannot be written anywhere."""
    base = sys.base_prefix
    return base if _is_ours(base) else _cache() or base


class _Place(str):
    """A directory in an installation scheme: `place`, unless another base is asked for (`venv` does)."""
    place = None
    # the variables of the scheme that must be those of this interpreter
    own = {"installed_base": "base_prefix", "installed_platbase": "base_exec_prefix"}

    def format(self, **names):
        if all(names[name] == os.path.normpath(getattr(sys, prefix)) for name, prefix in self.own.items()):
            return self.place
        return super().format(**names)


def _put(scheme, name, place, own=_Place.own):
    scheme[name] = _Place(scheme[name])
    scheme[name].place, scheme[name].own = place, own


def _place_library(schemes):
    """`stdlib` and `platstdlib` are the directory of `os`, which is in the binary or in LEANPYTHON_LIB. The second one is below
    the virtual environment, if there is one, as in CPython."""
    library = os.path.dirname(os.__file__)
    for scheme in schemes.values():
        for name, base, prefix in ("stdlib", "installed_base", "base_prefix"), ("platstdlib", "platbase", "base_exec_prefix"):
            if scheme[name] == f"{{{base}}}/{{platlibdir}}/python{{py_version_short}}":
                _put(scheme, name, library, {base: prefix, "platlibdir": "platlibdir"})


def build_time_vars():
    """The variables of the Makefile, for this interpreter and the place of its files."""
    if _DARWIN:
        from .build_vars_darwin import values
    else:
        from .build_vars import values
    base, dev = sys.base_prefix, prefix()
    out = {}
    for name, value in values.items():
        if type(value) is str:
            value = value.replace(_PREFIX, base)
            if dev != base:
                value = value.replace(f"{base}/include", f"{dev}/include").replace(f"{base}/{_CONFIG}", f"{dev}/{_CONFIG}")
            value = value.replace("cpython-312-x86_64-linux-gnu", _suffix()[1:-3]).replace("cpython-312-darwin", _suffix()[1:-3])
        out[name] = value
    sysconfig = sys.modules.get("sysconfig")
    if sysconfig:
        _place_library(sysconfig._INSTALL_SCHEMES)
    if dev != base and sysconfig:
        # the headers and the Makefile are not where the installation schemes say
        for scheme in sysconfig._INSTALL_SCHEMES.values():
            for name in ("include", "platinclude"):
                if scheme.get(name, "").startswith(("{installed_base}/include", "{installed_platbase}/include")):
                    _put(scheme, name, f"{dev}/include/python{_VERSION}")
        # `sysconfig` has it from its import, except when `importlib` read it from a library on disk (LEANPYTHON_LIB)
        sysconfig.get_makefile_filename = get_makefile_filename
    return out


def get_makefile_filename():
    """Return the path of the Makefile."""
    return f"{prefix()}/{_CONFIG}/Makefile"
