# A module that is read from the cache gives what it gave when it was compiled: identity, types and values of its constants, its
# docstrings, its positions. The program runs a module twice with an empty cache and shows what the first run says; the second must say the same.
import os, subprocess, sys, tempfile

MODULE = '''"""Docstring of the module: é € \\U0001f40d."""
import ctypes, sys, traceback

def bytes_():
    """Docstring
        with two lines."""
    text = b"Hello, World"
    before = sys.getrefcount(text)
    pointer = ctypes.c_char_p(text)
    yield "kept by ctypes", pointer._objects is text, sys.getrefcount(text) - before, pointer.value
    again = b"Hello, World"
    yield "same bytes", text is again, id(text) == id(again), text is other_bytes()
    yield "bytes with zeros", ctypes.string_at(b"a\\0b\\xff", 4), len(b""), b"" is bytes()
def other_bytes(): return b"Hello, World"

def from_marshal():
    import io, marshal
    data = marshal.dumps([b"Hello, World", bytes_.__code__])
    for name, (text, code) in ("loads", marshal.loads(data)), ("load", marshal.load(io.BytesIO(data))):
        yield name, ctypes.c_char_p(text)._objects is text, all(ctypes.c_char_p(c)._objects is c for c in code.co_consts if type(c) is bytes and c)

def tuples():
    a = (1, "deux", b"trois", (4.0, 5j), None, ...)
    b = (1, "deux", b"trois", (4.0, 5j), None, ...)
    yield "same tuple", a is b, a is other_tuple(), a[2] is b"trois", a[3] is (4.0, 5j), () is tuple([])
    yield "types in tuples", (1, 0), (1.0, 0.0), (True, False), (1, 0) is (1.0, 0.0), [type(x).__name__ for x in (1, 1.0, True, 1j)]
    yield "signs of zeros", (0.0, -0.0), (-0.0, 0.0), 0.0 is -0.0, (0j, -0j, complex(0.0, -0.0))
def other_tuple(): return (1, "deux", b"trois", (4.0, 5j), None, ...)

def sets(x=2):
    yield "in sets", x in {1, 2, 3}, x in {b"a", "a"}, 1.0 in {1, 2}
    consts = [c for c in sets.__code__.co_consts if isinstance(c, frozenset)]
    yield "frozensets", [sorted(c, key=repr) for c in consts], [type(c).__name__ for c in consts]

def numbers():
    yield "numbers", 10 ** 30, 123456789012345678901234567890, -5, 1e308 * 10, 1.5e-320, 0.1, 3.0, 2 ** 62, -2 ** 63, 0xffffffffffffffff
    yield "same number", 1e100 is 1e100, 10 ** 20 is 10 ** 20, 5j is 5j

def texts():
    yield "texts", ascii("é € \\U0001f40d \\ud800 \\0 \\x7f"), len("\\U0001f40d"), "" is str(), "a" "b" is "ab"
    yield "docstrings", ascii(__doc__), bytes_.__doc__, texts.__doc__, Class.__doc__, Class.method.__doc__
    yield "f-string", f"{1!r:>4}|{'x':<3}|{{}}|{2=}"

class Class:
    """Docstring of the class."""
    limit: "annotation" = 3
    def method(self, a, /, b=(1, 2), *args, c=b"d", **kw) -> "result":
        """Docstring of the method."""
        def inner(): return a, b
        return inner

def walk(code, depth=0):
    yield code, depth
    for c in code.co_consts:
        if hasattr(c, "co_code"): yield from walk(c, depth + 1)
def codes():
    top = compile(open(__file__).read(), __file__, "exec")
    here = {(c.co_qualname, c.co_firstlineno): c for f in (bytes_, tuples, sets, numbers, texts, codes, fails, walk, Class.method) for c, _ in walk(f.__code__)}
    for c, depth in walk(top):
        known = here.get((c.co_qualname, c.co_firstlineno))
        if known is None: continue
        yield ("code", c.co_qualname, known == c, hash(known) == hash(c), known.co_code == c.co_code, list(known.co_positions()) == list(c.co_positions()),
               known.co_linetable == c.co_linetable, known.co_exceptiontable == c.co_exceptiontable, [type(x).__name__ for x in known.co_consts],
               repr([x for x in known.co_consts if not hasattr(x, "co_code") and not isinstance(x, frozenset)]) == repr([x for x in c.co_consts if not hasattr(x, "co_code") and not isinstance(x, frozenset)]),
               known.co_names, known.co_varnames, known.co_freevars, known.co_cellvars, known.co_flags, known.co_stacksize, known.co_firstlineno)
    m = Class.method
    yield "function", m.__defaults__, m.__kwdefaults__, m.__annotations__, Class.__annotations__, m.__qualname__, Class().method(1).__qualname__

def fails():
    try: (lambda x: x["é"] + (1 /
        0))({"é": 1})
    except ZeroDivisionError as e:
        for f in traceback.extract_tb(e.__traceback__): yield "position", f.name, f.lineno, f.end_lineno, f.colno, f.end_colno, f.line
        yield "traceback", [l for l in "".join(traceback.format_exception(e)).splitlines() if "File" not in l]

def show():
    for f in bytes_, from_marshal, tuples, sets, numbers, texts, codes, fails:
        for line in f(): print(*map(repr, line))
'''

with tempfile.TemporaryDirectory() as directory:
    cache = os.path.join(directory, "cache")
    path = os.path.join(directory, "constants.py")
    with open(path, "w", encoding="utf-8") as f: f.write(MODULE)
    # a file that has just changed is not kept
    os.utime(path, (1e9, 1e9))
    environment = {**os.environ, "PYTHONPATH": directory, "LEANPYTHON_CACHE": cache, "PYTHONPYCACHEPREFIX": cache, "PYTHONHASHSEED": "0", "PYTHONIOENCODING": "utf-8"}
    environment.pop("PYTHONDONTWRITEBYTECODE", None)
    outs, kept = [], []
    for run in range(3):
        done = subprocess.run([sys.executable, "-W", "ignore", "-c", "import constants; constants.show()"], cwd=directory, env=environment, capture_output=True, encoding="utf-8")
        outs.append(done.stdout + done.stderr)
        kept.append(any(files for _, _, files in os.walk(cache)))
print(outs[0], end="")
print("something was kept:", kept)
for run in 1, 2:
    first, other = outs[0].splitlines(), outs[run].splitlines()
    print(f"run {run + 1} says the same:", first == other)
    for a, b in zip(first, other):
        if a != b: print("-", a), print("+", b)
