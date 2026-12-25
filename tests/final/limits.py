"""limits.py README [known.txt]: each reason of kind `limit` in known.txt must have its line in "Known limitations" of the README
(or in "Embedding", for the reasons that begin with that word).
WANT gives, for a reason, words that must stand together in one line there. A reason without words here is a fault too."""
import re, sys, os
WANT = {
    "C code cannot replace the evaluation of frames (PEP 523)": "PEP 523",
    "C code that writes into a tuple that the program holds changes only what C sees": "C code that writes into a tuple.*changes only what C code sees",
    "Python code does not run on the first thread of the process": "Python code does not run on the first thread",
    "`Py_REFCNT` in C counts the references of C only: it is not what `sys.getrefcount` says of the class": "`Py_REFCNT` in C counts",
    "after `gc.set_threshold(1)` a collection does not begin at the very next object: they are counted by 1024": r"after `gc\.set_threshold\(1\)` a collection does not begin",
    "`PyUnstable_GC_VisitObjects` does not see a list that only C holds": "`PyUnstable_GC_VisitObjects` does not see a list",
    "`ma_version_tag` changes too when the value written is the same one": "`ma_version_tag`.*also when the value was the same",
    "`sys.getsizeof` of classes and of what CPython rounds up is that of this interpreter": "`sys.getsizeof`.*for classes, lists",
    "`sys.getsizeof` of picklers and unpicklers is that of this interpreter": "`sys.getsizeof`.*picklers, unpicklers",
    "an allocator made to fail does not reach the memory of Lean's values": "`PyMem_SetAllocator`.*an allocator made to fail does not raise",
    "conversions of integers do not go through `_pylong`": "never call `_pylong`",
    "dicts have one form of table: `sys.getsizeof` does not change with it": "[Dd]icts have one form of table",
    "garbage is emptied in another order than by `tp_clear`": "parts are emptied in an order that is not CPython's",
    "modules of the library are never frozen": "Modules of the library are never frozen",
    "no `opcode` events in a function that ran already when tracing began": "already running when tracing.*`opcode` events",
    "numbers and strings compare by value with `is`": "Numbers, strings, ranges and slices compare by value with `is`",
    "slower: the server of the test waits 1 ms for the client (three times of four; run without root only)": "LeanPython is slower than CPython 3.12",
    "slower: generators nested 20,000 deep take 2 to 6 minutes before the `RecursionError` (CPython: 3 to 11 s)": "Generators nested 20,000 deep",
    "slower: a million objects of C, one in the other, take 16 to 20 s: the delay of a test, on a loaded machine": "LeanPython is slower than CPython 3.12",
    "slower: 254 s on an M1 Pro, beyond a limit of 120 s for a test": "LeanPython is slower than CPython 3.12",
    "slower: 106 s alone on an M1 Pro, beyond a limit of 120 s when others run": "LeanPython is slower than CPython 3.12",
    "surrogates are kept as private characters": "exclude surrogates.*private characters",
    "the loader of the library in the binary is not one of CPython's": "a loader of their own, which is not `SourceFileLoader`",
    "the memory of an object that ended is not given at once to the next one: `id()` does not repeat": r"`id\(\)` of a new object is seldom",
    "the private functions of the parser (`_PyArena_*`, `_PyUnicode_ScanIdentifier`…) are not there for extensions": "private functions of CPython's parser.*absent",
    "the runtime opens descriptors of its own before the program": "opens descriptors .*before the program",
    "version tags of types are not kept as CPython keeps them": "[Vv]ersion tags of types",
    "gdb cannot show the frames and values of Python": "`gdb`",
    "`PyFunction_SetVectorcall` raises `NotImplementedError`": "`PyFunction_SetVectorcall` raises `NotImplementedError`",
    "`id()` of a text or a number is not an address for C": r"`id\(\)` of a text or a number is not an address",
    "what the last statement of a function released is finalized once the function is left": "What the last statement of a function released is finalized once the function is left",
    "embedding: the hash seed is chosen before the library is loaded, not in `PyConfig`": "Not supported: choosing the hash seed in `PyConfig`",
    "embedding: the global structure `_PyRuntime` is not there": "Not supported: .*`_PyRuntime`",
    "embedding: the library is in the binary, and neither `pybuilddir.txt` nor `pyvenv.cfg` is looked for": "`pybuilddir.txt`.*`pyvenv.cfg`",
    "embedding: code has specialized instructions only if the program asks for them": "specialized instructions.*only if it asks for them",
}
readme = open(sys.argv[1]).read()
part = readme[readme.index("## Known limitations"):]
part = part[:part.index("\n## Design")].splitlines()  # with "Performance"
embedding = readme[readme.index("\n## Embedding") + 1:]
embedding = embedding[:embedding.index("\n## ")].splitlines()
known = sys.argv[2] if len(sys.argv) > 2 else os.path.dirname(os.path.abspath(__file__)) + "/../cpython/known.txt"
bad = 0
seen = set()
for l in open(known):
    f = l.rstrip("\n").split(" | ", 2)
    if l.startswith("#") or len(f) < 3 or f[1] != "limit" or f[2] in seen: continue
    seen.add(f[2])
    if f[2] not in WANT: bad += 1; print("no words given here:", f[2])
    elif not any(re.search(WANT[f[2]], x) for x in (embedding if f[2].startswith("embedding") else part)): bad += 1; print("NOT IN THE README:", f[2])
print(len(seen), "limits,", bad, "without their line")
sys.exit(bad > 0)
