# What the own tests of packages in pure Python showed

Compared test by test with CPython 3.12.16 (`tests/packages/pure.py`). Defects of LeanPython only; each was reduced to a small program.

| found with | version | program | CPython | LeanPython | state |
|---|---|---|---|---|---|
| starlette, test_gzip | 82c36f9 and before | `threading.Thread(target=zlib.compress, args=(os.urandom(65536),)).start()` | nothing | signal 11: `Zlib.tokens` and its `next` call each other once a byte, the stack of the thread is too small | told to the pilot |
| anyio, test_taskgroups | 82c36f9 | `ExceptionGroup("g", [ValueError(1), TypeError(2)]).split(ValueError)[0].__suppress_context__`, the same with `subgroup` and after `except*` | True | False | told to « langage » |
| anyio, starlette | 82c36f9 | `async for` in an asynchronous generator over an object whose `__anext__` is a coroutine function | works | TypeError | known, corrected by f2edbc7 |
| black, test_format | 82c36f9 | `a[*b or c]`, `a[*b if c else d]`, `a[*b < c]`, `a[*lambda: 1]` | valid | invalid syntax | told to « langage » |
| trees.py on black | 82c36f9 | `ast.parse('U""').body[0].value.kind` | None | 'u' | told to « langage » |
| trees.py on black | 82c36f9 | first line of the code of a bound that is not on the line of its type parameter | the bound's | the parameter's | told to « langage » |
| trees.py on black | 82c36f9 | `def a():` with `return 3`, then `await b`, then `yield 2` | 'return' with value in async generator | 'await' outside async function | told to « langage » |
| tornado, util_test | 82c36f9 | a stream of stored blocks read by `zlib.decompressobj(31).decompress(x, 1)` until `unconsumed_tail` is empty | all the bytes | the last one is missing | told to the pilot |
| markdown-it-py, test_cli | 82c36f9 | `TextIOWrapper`: `read()`, `seek(0)`, `reconfigure(encoding="utf-8")` | accepted | UnsupportedOperation | told to the pilot |
| pyflakes, test_api | 82c36f9 | `compile(b"\xff\0", "f", "exec")`, `compile(b"# coding: foo\n\0", "f", "exec")` | source code string cannot contain null bytes | the error of the decoding | told to « langage » |
| beside it | 82c36f9 | `compile(b"\xff", "f", "exec")`: end_offset of the error | -1 | 2 | told to « langage » |
| django, forms_tests | 82c36f9 | `json.dumps` of a subclass of `list` or `tuple` that redefines `__iter__` | what `__iter__` gives | what the list holds: `[]` for the errors of a form | told to « langage » |
| `tests/final/subclasses.py`, beside it | 82c36f9 | `array.array`, `complex`, `b"%s" %`, `Element(…, attrib)`, `str.maketrans`, `S("a") % ()`, `x[0:1] = x` with subclasses | | | told to « langage » |
| trio, test_asyncgen | b780162 | `id(agen)` in the two hooks of `sys.set_asyncgen_hooks` | the same | two values | told to « langage » |
| beside it | b780162 | the object of `async for`, `async with`, `[… async for …]` once it is over | freed at once | freed when the function ends | told to « langage » |
| anyio, test_pytest_plugin (hypothesis) | b780162 | code after a callback of `sys.monitoring` gave `DISABLE` (`tests/final/tracing.py`) | at full speed | 10 to 50 times slower | told to the pilot |
| pytest, test_faulthandler | b780162 | a second `faulthandler.enable(file)`: where the line « Fatal Python error » goes | the new file | the old one | told to the pilot |
| beside it | b780162 | `os.kill(os.getpid(), 11)`, the same with 7 | the process ends | goes on | told to the pilot |
| hypothesis, beside it | b780162 | `sys.monitoring`: an event taken away from a tool and given back, where the tool had answered `DISABLE` | told again | never told | corrected with the speed of `DISABLE` |
| celery, test_canvas (4) | b780162 | `json.dumps` of a subclass of `list` with its own `__iter__` (as django): the messages of groups had no tasks | what `__iter__` gives | the list itself, `[]` | told to « langage » |
| dulwich, test_index (4) | b780162 | `os.stat_result` of a tuple of 10: `st_atime`, `st_mtime`, `st_ctime` | the elements 7 to 9 | `None`, and `?=` in the repr | told to « langage » |
| sqlalchemy, test_memusage (2) | b780162 | a weak reference with a callback that ends before its object: the callback | freed at once | freed by the next collection | told to « langage » |
| pylint, test_self | b780162 | the order in which a collection finishes the objects of a cycle: a file in it (`tests/final/finalizers.py`) | what was written is there | lost, 0 bytes | told to the pilot |
| pylint, test_functional | b780162 | the warning for `'\8'` | invalid escape sequence | invalid octal escape sequence | told to « langage » |
| celery, test_redis (too slow) | c4d76ce | a thread that takes a lock again at once, while others wait (`tests/final/starve.py`) | they get it | never | corrected: the lock is handed over |
| beside it | c4d76ce | Ctrl-C at the end of the body of a `with lock` | the lock is free | sometimes taken for ever | corrected |
| mypy, teststubtest (1) | c4d76ce | `"__new__" in vars(re.Match)`, and of 59 other classes (`tests/final/special.py`) | False | True | told to « langage » |
| sphinx, autodoc signatures (3) | c4d76ce | `def f[T](): pass`: `f.__type_params__[0].__module__` | `typing` | the module of the program | told to « langage » |
| simplejson (2) | de79f57 | `Py_TPFLAGS_HEAPTYPE` of a built-in class (`deque`, `chain`…): `ht_name` | the name | NULL: signal 11 in `simplejson.dumps(itertools.chain())` | told to the pilot |
| orjson, test_dict (never ends, 2 times of 3) | de79f57, c4d76ce, 39d4b93 | `gc.collect()` with 17,000,000 lists in one (`tests/final/bigheap.py`) | 1.3 s | no end after 100 s | told to the pilot, who corrects it |
| pydantic-core (958 fail) | de79f57, not c4d76ce | `gc.get_referents` of an object of a module in C | what it holds | `[]` | told to the pilot, who corrects it |
| contourpy (1123) | de79f57, c4d76ce | an enumeration of pybind11: `ZInterp.Linear == ZInterp.Linear` | True | False | told to the pilot; the cause was not looked for |
| lz4, test_frame_5 (1) | de79f57 | the memory of `tracemalloc.take_snapshot()` | not counted | counted | told to « langage » |

pylint, the 26 others: 11 are the names in the folder of the library (ours has `_dev`, `_repl`… and no `msilib`, `test`); 14 fail with the CPython used here because it runs
from the folder where it was built: astroid opens no extension (`math`…) outside the standard library, seen with `--unsafe-load-any-extension=y`, checked on `math.nan` only
(probably the 5 of astroid too); 1, test_worker_initialize_reregisters_custom_plugins, was not looked into.

sqlalchemy: 46 tests more failed at first and pass alone; files that run at once share a database of sqlite there. coverage: 30 tests fail with CPython and pass here,
the cause was not looked for.

c4d76ce (locks and signals of `with` corrected there): celery, trio, dulwich, jinja2, django, sympy, pygments, aiohttp have no test that differs. sqlalchemy, `test_proxied_attribute`, is
left of the two: `gc.collect()` returns 85 where CPython returns 77 and the test allows 79, as on b780162; the content of an object of a
subclass of `dict`, `set`, `list`, `frozenset`, and of `defaultdict` and `OrderedDict`, is counted and kept in `gc.garbage` as one object more (`tests/final/counted.py`); told to « langage ». 4 tests of sqlalchemy end the process with signal 11, with CPython too when they run alone or in the first run; the cause was not looked for.
pylint: the two of ours are gone; the 26 left are the names of the library and those that fail with the CPython used here.

de79f57, packages with native code: msgpack, ujson, rpds-py, yarl, propcache, frozenlist, wrapt, regex, shapely, kiwisolver, zstandard, pynacl have no test that differs. The five
files that do not run for lz4 miss `lz4.stream`, which the wheel does not have, with both. Not run, though they are in `pure.txt`: psutil (stopped), jsonschema, packaging, cattrs, marshmallow,
httpx, uvicorn, fastapi, python-dateutil, typing-extensions, pydantic, scikit-learn, scipy. rich, hypothesis and protobuf have no tests on PyPI.

Not a defect to correct: tornado asks for `gc.DEBUG_STATS` (NotImplementedError, on purpose).

Speed: black compiled by mypyc (the wheel of PyPI) takes 15 times as long as with CPython, and 2.5 times as long as black in pure Python with LeanPython.

Found beside them, by programs of ours, on 82c36f9:

- `tests/final/deep.py`, large inputs in a thread: `rsplit()` of a text that is not ASCII, slices with a step assigned to or deleted from a `bytearray`, `lzma.decompress`, the decoders of the Chinese, Japanese and Korean encodings with `ignore` or `replace` end the interpreter
- `tests/final/growth.py`, time that grows with the square of the size: `dict.popitem`, `OrderedDict.popitem` and `move_to_end(k, False)`, a full `lru_cache`, `copy_context`, `bytearray.pop`, places in texts that are not ASCII (`s[i:j]`, `find`, `startswith`, `StringIO.read`)
