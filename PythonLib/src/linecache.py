"""Lines of source files, cached."""
_cache = {}


def getlines(filename, module_globals=None):
    if filename not in _cache:
        try:
            with open(filename, encoding="utf-8") as f:
                _cache[filename] = f.readlines()
        except (OSError, UnicodeDecodeError):
            return []
        if _cache[filename] and not _cache[filename][-1].endswith("\n"):
            _cache[filename][-1] += "\n"
    return _cache[filename]


def getline(filename, lineno, module_globals=None):
    ls = getlines(filename, module_globals)
    return ls[lineno - 1] if 1 <= lineno <= len(ls) else ""


def clearcache():
    _cache.clear()


def checkcache(filename=None):
    if filename is None:
        _cache.clear()
    else:
        _cache.pop(filename, None)
