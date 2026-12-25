"""Import of the library embedded in the executable, and start of importlib."""
import _embed
import sys

_root = None
_boot = None
_ext = None


def _module_name(path):
    """Module that a file or directory below the root stands for."""
    if path == _root:
        return ""
    if type(path) is str and path.startswith(_root + "/"):
        name = path[len(_root) + 1:]
        if name.endswith("/__init__.py"):
            name = name[:-12]
        elif name.endswith(".py"):
            name = name[:-3]
        return name.replace("/", ".")
    return None


def _make(ext):
    class EmbeddedLoader(ext._LoaderBasics):
        """Loader of modules embedded in the executable."""

        def __init__(self, fullname, path):
            self.name = fullname
            self.path = path

        def __eq__(self, other):
            return self.__class__ == other.__class__ and self.__dict__ == other.__dict__

        def __hash__(self):
            return hash(self.name) ^ hash(self.path)

        def _source(self):
            source = _embed.source(_module_name(self.path))
            if source is None:
                raise ImportError(f"cannot find {self.path!r}", name=self.name, path=self.path)
            return source

        def get_filename(self, fullname=None):
            return self.path

        def is_package(self, fullname=None):
            return self.path.endswith("/__init__.py")

        def get_source(self, fullname=None):
            return self._source()

        def get_code(self, fullname=None):
            code = _embed.code(_module_name(self.path), self.path, sys.flags.optimize)
            if code is None:
                self._source()
            return code

        def source_to_code(self, data, path, *, _optimize=-1):
            return compile(data, path, "exec", dont_inherit=True, optimize=_optimize)

        def get_data(self, path):
            name = _module_name(path)
            source = _embed.source(name) if name and path.endswith(".py") else None
            if source is None:
                import _io
                with _io.FileIO(path, "r") as file:
                    return file.read()
            return source.encode()

        def get_resource_reader(self, module):
            from importlib.readers import FileReader
            return FileReader(self)

    class EmbeddedFinder:
        """Finder for one directory of the embedded library."""

        def __init__(self, path):
            name = _module_name(path)
            if name is None or (name and not _embed.is_package(name)):
                raise ImportError("not part of the embedded library", path=path)
            self.path = path
            self._prefix = name + "." if name else ""

        def find_spec(self, fullname, target=None):
            last = fullname.rpartition(".")[2]
            if not self._prefix and _embed.is_replacement(last):
                # a real package that is installed goes before what stands for it here
                spec = ext.PathFinder.find_spec(fullname, [path for path in sys.path if path != self.path])
                if spec is not None and spec.loader is not None:
                    return spec
            package = _embed.is_package(self._prefix + last)
            if package is None:
                # in CPython these modules are files of this directory
                if not self._prefix and _embed.is_optional(last):
                    return _boot.BuiltinImporter.find_spec(last)
                return None
            base = self.path + "/" + last
            if package:
                path = base + "/__init__.py"
                return ext.spec_from_file_location(fullname, path, loader=EmbeddedLoader(fullname, path), submodule_search_locations=[base])
            path = base + ".py"
            return ext.spec_from_file_location(fullname, path, loader=EmbeddedLoader(fullname, path))

        def invalidate_caches(self):
            pass

        def iter_modules(self, prefix=""):
            seen, builtin = set(), sys.builtin_module_names
            for name in sorted(_embed.names()):
                if name.startswith(self._prefix):
                    last = name[len(self._prefix):]
                    if last and "." not in last and last not in seen:
                        seen.add(last)
                        yield prefix + last, _embed.is_package(name)
            if not self._prefix:
                # once imported they are among the built-in names, like the others that CPython has as files
                for name in _embed.optional():
                    if name not in builtin and name not in seen:
                        yield prefix + name, False

        def __repr__(self):
            return f"EmbeddedFinder({self.path!r})"

    return EmbeddedLoader, EmbeddedFinder


def _fix(name, module):
    """Give a module loaded at start-up the attributes importlib would have set."""
    path = getattr(module, "__file__", None)
    if not isinstance(path, str):
        if name in sys.builtin_module_names:
            spec = _boot._spec_from_module(module, _boot.BuiltinImporter)
            # `_decimal` calls itself `decimal`; see `setup`
            spec.name = name
            _boot._init_module_attrs(spec, module)
        return
    if _module_name(path) is not None:
        loader = EmbeddedLoader(name, path)
    else:
        loader = _ext.SourceFileLoader(name, path)
    if name in ("__main__", "__mp_main__"):
        module.__loader__ = loader
        return
    spec = _ext.spec_from_file_location(name, path, loader=loader, submodule_search_locations=module.__dict__.get("__path__"))
    module.__spec__ = spec
    module.__loader__ = loader
    if spec.cached:
        module.__cached__ = spec.cached


def _keep_trees(ext):
    """Keep the compiled code that goes into `.pyc` files in a form of our own too, in the cache directory: it is much faster to read."""
    timestamp_pyc = ext._code_to_timestamp_pyc
    hash_pyc = ext._code_to_hash_pyc
    compile_bytecode = ext._compile_bytecode
    write_atomic = ext._write_atomic
    made = mark = None

    def _write_atomic(path, data, *mode):
        # `marshal` does not look at what follows its data: the mark tells our files from those that somebody made or changed
        if data is made:
            data += mark
        write_atomic(path, data, *mode)

    def _code_to_timestamp_pyc(code, mtime=0, source_size=0):
        nonlocal made, mark
        made = data = timestamp_pyc(code, mtime, source_size)
        mark = _embed.mark(code, data)
        # for `py_compile`, `_embed.find` does it at the first import: many installed modules are never used
        if sys._getframe(1).f_code.co_name == "get_code":
            _embed.keep(code, data)
        return data

    def _code_to_hash_pyc(code, source_hash, checked=True):
        nonlocal made, mark
        made = data = hash_pyc(code, source_hash, checked)
        mark = _embed.mark(code, data)
        _embed.keep(code, data)
        return data

    def _compile_bytecode(data, name=None, bytecode_path=None, source_path=None):
        # `importlib` has checked the file, and gives a view of what follows its first 16 bytes
        if type(data) is memoryview and type(data.obj) is bytes and type(source_path) is str and len(data) + 16 == len(data.obj):
            code = _embed.find(source_path, data.obj)
            if code is not None:
                ext._bootstrap._verbose_message("code object from {!r}", bytecode_path)
                return code
        return compile_bytecode(data, name, bytecode_path, source_path)

    ext._code_to_timestamp_pyc = _code_to_timestamp_pyc
    ext._code_to_hash_pyc = _code_to_hash_pyc
    ext._compile_bytecode = _compile_bytecode
    ext._write_atomic = _write_atomic


def setup(boot, ext, old, root):
    global _root, _boot, _ext, EmbeddedLoader, EmbeddedFinder
    import _imp
    _root, _boot, _ext = root, boot, ext
    sys.meta_path = []
    sys.path_hooks = []
    sys.path_importer_cache = {}
    boot._install(sys, _imp)
    if "_decimal" in sys.modules:
        sys.modules["_decimal"].__spec__.name = "_decimal"
    boot._install_external_importers()
    _keep_trees(ext)
    EmbeddedLoader, EmbeddedFinder = _make(ext)
    sys.path_hooks.insert(0, EmbeddedFinder)
    for name in old + [__name__]:
        module = sys.modules.get(name)
        if module is not None and module.__dict__.get("__spec__") is None:
            _fix(name, module)
    # debuggers skip the frames of the import system by this name
    globals()["__name__"] = "importlib._embedded"
    import zipimport
    sys.path_hooks.insert(0, zipimport.zipimporter)
    zipimport.__dict__.pop("__file__", None)
    zipimport.__spec__ = boot.FrozenImporter.find_spec("zipimport")
    if zipimport.__spec__.loader_state.filename:
        zipimport.__file__ = zipimport.__spec__.loader_state.filename
    zipimport.__loader__ = boot.FrozenImporter
    # what was loaded since `old` was made (`zipimport` needs `time`): `_bootstrap._setup` came too early for it
    for name, module in list(sys.modules.items()):
        if name not in old and module.__dict__.get("__spec__") is None:
            _fix(name, module)
