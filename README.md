# leanPython

**Warning: This codebase was vibe-coded with Claude. Do not use this for anything of value.**

No theorem proving is involved yet. This is plain Lean4 code that happens to be written in a language with a proof assistant -- we're not using that capability at this stage.

LeanPython is a Python 3.12 interpreter written in Lean 4 (v4.37.1). It has two goals:

1. **To behave like CPython 3.12.16**: the same language, the same standard library, the same tools (`pip`, `venv`, `setuptools`), and the same C API, so that extension modules compiled for CPython load unchanged. CPython's own test suite is the measure.
2. **To run the [leanSpec](https://github.com/leanEthereum/leanSpec) Ethereum consensus specification**, so that Python specs are usable from within Lean 4.

**Contents**: [Status](#status) · [Features](#features) · [Getting started](#getting-started) · [Installing packages](#installing-packages) · [Embedding](#embedding-the-interpreter-in-a-c-program) · [What has been done](#what-has-been-done) · [What remains to be done](#what-remains-to-be-done) · [Known limitations](#known-limitations) · [Performance](#performance) · [Design](#design) · [Testing](#testing) · [Project structure](#project-structure)

## Status

*25 December 2026.* The project was taken over on 21 December 2026, after nine months without a change. The interpreter core was rewritten. **The final version is `e30da26`**, and the figures of this page are its own unless another version is named: it was measured whole, once, by three sessions, each on a machine of its own. What comes after it is documentation, tests and the [continuous work](#continuous-work). [HANDOFF.md](HANDOFF.md) says how to go on with the project ([PASSATION.md](PASSATION.md) in French, shorter), and [JOURNAL.md](JOURNAL.md) what was done day by day.

| Area | State | Measure |
| --- | --- | --- |
| Language | complete, small differences left | the bytecode it generates equals CPython's on 1217 files of the library |
| Standard library | complete, except what is listed below | 99.49 % of the 42,871 tests that CPython's own suite runs give CPython's result; no crash, no test without a result ([table](tests/final/results/e30da26/table.md)) |
| `pip` and PyPI | works, binary wheels included | all 133 of our list of widely used packages give CPython's output in one real use each ([table](tests/packages/PACKAGES.md)) |
| Packages with native code | ten packages checked in depth, suites of others | same output as CPython for each of the ten; suites: `gevent` 133 files of 135, `greenlet` 170 tests of 172 (the two others are about memory, and one of these passes in some runs), `uvloop` 530 of 532 (the two want IPv6), `msgspec` 7,469 tests as CPython and 13 not, each with its reason |
| C API and embedding | works | small extension modules (`tests/capi`) print what CPython prints; programs in C can embed the interpreter |
| Systems | Linux x86-64; macOS on Apple processors since 25 December 2026 | on macOS, of 41,922 tests of CPython's suite 24 fail, each with its reason; nine of the ten native packages checked, the tenth wants a database server ([docs/macos.md](docs/macos.md)). Linux on ARM64 and Windows: no |
| Specialized bytecode | works, for display | `test_dis` and `test_opcache` pass |
| `tracemalloc` | works | the 51 tests of `test_tracemalloc` pass |
| Several interpreters in one process | works; they take turns | CPython's 209 tests of `_xxsubinterpreters`, `_xxinterpchannels` and `interpreters` pass (16 skipped, as in CPython) |
| Speed | slower than CPython | <!-- speed.py mean -->2.8 times the processor time, 2.30 times the instructions, geometric means over 64 programs<!-- /mean --> |
| Final check | done on 25 December 2026 on `e30da26`; Odoo on the versions named below | the 669 parts of CPython's suite, 624 of them as CPython: 97 tests fail here only and 120 are skipped here only, each with a [reason](tests/cpython/known.txt); a build from a fresh clone; the 174 programs of `tests/conformance`, also with `LEANPYTHON_GCCHECK=1`; the C API, embedding, leanSpec, 21 locales, packages, threads, memory, speed, macOS syntax; see the [plan](#order-of-the-work) |
| Odoo 20, Community and Enterprise | their databases with demo data, the answers of the server and the steps in a browser are as with CPython | Odoo's own tests: Community 9,775 of 9,778 as with CPython in 24 groups, on four earlier versions, and `website` since then 456 of 456 within Odoo's limits of memory; Enterprise 4,146 of 4,147 in 21 groups, all but two of them on `c9c3b39`, the version before the last lots. In 2.7 and 2.8 times CPython's time. The one test of Enterprise is a step in the browser where two answers come in another order ([docs/odoo.md](docs/odoo.md)) |

Since then, `b25a4ef` (26 December), where `is` compares addresses ([docs/identity.md](docs/identity.md)), gives **99.66 %** on the whole suite on Linux: 641 parts of 669 as CPython, no crash, 25 tests that fail here only instead of 97, each with its reason ([list](tests/final/results/b25a4ef/here_only.txt)); one of them, `test_realpath_invalid_paths`, comes from a directory `/nonexistent` on the machine of the measure. 122 more tests are skipped here only. On `a169d97`, later that day, 20 tests fail here only, and nothing is worse ([list by part](tests/final/results/a169d97/suite.txt)); `fb0a086` (27 December) gives the same ([the 20 tests](tests/final/results/fb0a086/here_only.txt)). `e281e6d`, where texts with surrogates are as in CPython ([how](docs/texts.md)), leaves **17** ([list, by reason](tests/final/results/e281e6d/here_only.txt)), and nothing is worse; on a Mac, 21 of 41,922 fail ([docs/macos.md](docs/macos.md)). Of 258 deep operations, 7 end in another way than with CPython; of 180 loops, 3 take memory in another way.

How to read the 99.49 %: CPython 3.12.16 runs 42,871 tests in the 669 parts of its suite on the same machine; what fails, crashes, is too slow or is skipped here only counts against us (25 tests fail with both). The first frozen version, `acc1534`, gave 99.39 %. When memory is nearly used up, programs still end where CPython goes on: 14 of 60 cases with native packages under a limit (`tests/packages/limit.py`).

## Features

**Language**: all of Python 3.12's syntax, including generators and coroutines, `match`, decorators, `async`/`await`, exception groups (`except*`), type parameters (`def f[T]`, `type X = ...`), metaclasses and descriptors, `exec`/`eval`, tracebacks, and an interactive session. Syntax errors carry CPython's messages and positions.

**Standard library**: the pure Python modules of CPython 3.12.16, unmodified, over modules written in Lean for what CPython writes in C (`_io`, `_datetime`, `_decimal`, `_pickle`, `_sre`, `_socket`, `_asyncio`, `zlib`, …). `ssl`, `sqlite3`, `ctypes`, `curses`, `tkinter`, `readline`, `dbm`, `crypt` and `uuid` use the system's libraries, loaded at run time as CPython does; without the library the module is absent.

**Introspection**: `dis`, `marshal` and `co_code` give CPython's bytecode; `sys.settrace`, `sys.setprofile` and `sys.monitoring` report the same events; debuggers can jump to another line.

**Packaging**: virtual environments, `pip`, `setuptools`, `wheel`, `build` and the usual build backends work, for pure Python packages and for packages with native code, see [Installing packages](#installing-packages).

**C API**: the functions, macros and memory layout of `Python.h` for CPython 3.12, written in Lean. What Debian ships as `python3-dev` (headers, `python3.12-config`, `pkg-config` files, `libpython3.12` shared and static) can be produced and installed.

**Third-party packages** come from PyPI. To run leanSpec without installing anything, the binary also holds replacements, in Python and limited to what leanSpec needs, of `pydantic`, `pydantic_core`, `annotated_types`, `typing_extensions`, `numpy`, `numba`, `pytest`, `hypothesis`, `yaml`, `httpx`, `aiohttp`, `aioquic`, `cryptography`, `Crypto`, `prometheus_client` and `lean_multisig_py`, and a small SQL engine for systems without the library of SQLite. Programs see them only with `LEANPYTHON_REPLACEMENTS=1` in the environment, and a package that is installed always goes before its replacement. Where leanSpec allows it, install the real ones: `pydantic`, `numpy` and `pytest` from PyPI run its tests here (`numba` not yet, see [known faults](#known-faults)).

The replacements were compared with the real packages under CPython on 24 December, and nearly all of them gave some wrong results without an error: `a[::-1] = a` did nothing, `np.uint8(300)` gave 44, `Union[float, int]` in `pydantic` made 1.0 of 1, `yaml.safe_load("a: 1:30")` gave a text in place of 90, `yaml.safe_dump` wrote the text `1:30` without quotes, so that it is read back as a number, label values of `prometheus_client` were not escaped, `httpx` left out options that it did not know. Each case that we found is corrected or raises `NotImplementedError`:

| Replacement of | Compared | Wrong values left, as far as we know |
| --- | --- | --- |
| `numpy` 2.5.5 | 685 lines and 30,000 random operations | none |
| `pydantic` 2.14.4 (with `pydantic_core`, `annotated_types`) | about 350,000 random or listed cases of types, models, output and JSON schemas; between 2 % (models) and 15 % (pairs of types in a union) are refused | none; the words of the errors about JSON syntax and dates may differ |
| `yaml` 6.0.5 | about 13,000 random documents and values; two in five are refused (anchors, tags, scalars over several lines, …) | none |
| `cryptography` 51.0.1, `Crypto` 4.8.0 (`keccak`), `prometheus_client` 0.27.0, `httpx` 0.29.0 with `aiohttp` 3.14.5 | about 2,900 cases | the default registry of `prometheus_client` lacks the metrics of the process |
| `pytest` 9.2.0 | 1,041 results of `raises`, `approx`, identifiers, fixtures, marks | `async` tests pass without a plugin |
| `numba` | not comparable: functions run as they are, in Python | integers do not wrap around at 64 bits |
| `hypothesis` | not comparable: other random values | fewer kinds of values are tried |
| SQLite (`_sqlite3`), used only where its library is missing | one program of some twenty statements (`tests/libraries.sh`) | not compared at length; it refuses joins, views, triggers, `ALTER TABLE` and more, and its `sqlite_version` is `0.0.0`, which no SQLite has |

`tests/replacements.sh` repeats a part of it, about 10,800 results recorded with CPython and the real packages.

## Getting started

Install [elan](https://github.com/leanprover/elan) (the Lean version manager):

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
```

Clone and build:

```bash
git clone --recurse-submodules https://github.com/idealson-nexources/leanPython.git
cd leanPython
lake build
```

If you already cloned without `--recurse-submodules`, run:

```bash
git submodule update --init --recursive
```

**On a Mac with an Apple processor** the same commands work, with the command line tools of Xcode; `brew install openssl@3` gives `ssl`, and `brew install python@3.12` the CPython that the tests compare with. [docs/macos.md](docs/macos.md) says what differs there.

The first build downloads the Lean toolchain and compiles everything: count on about half an hour with four processors. The result is one program of about 60 MB that contains the Python library.

Write a Python file and run it:

```bash
echo 'print("Hello, World!")' > hello.py
lake exe leanPython hello.py
```

The binary takes the usual options: `leanPython [-c command | -m module | file | -] [arg ...]`, and opens an interactive session without arguments. `-m unittest` runs test files, and so does `-m pytest` when `pytest` is installed.

See [Testing](#testing) for the test suites.

## Installing packages

```bash
lake exe leanPython -m venv env && . env/bin/activate
pip install requests
```

Extension modules are compiled with CPython's own headers and the variables that `sysconfig` gives, as with `python3-dev`. A compiler needs real files: they are written once to `~/.cache/leanpython` (or `$XDG_CACHE_HOME/leanpython`), unless the interpreter was installed with them:

```bash
lake exe leanPython -m _dev install /opt/leanpython   # bin/python3.12, python3.12-config, include/, lib/pkgconfig/
lake exe leanPython -m _dev config --includes         # what python3.12-config prints, without installing
```

`sysconfig` describes CPython's build on x86-64 Linux, or Homebrew's on macOS, so its `MODULE_*` variables are about modules that are written in Lean here.

**Binary wheels**: `sys.implementation.name` is `cpython`, so that `pip` takes the wheels that PyPI holds for CPython 3.12 (`cp312`, `abi3`), which load without being compiled again. In a new environment, `pip` takes a few seconds for each of the packages below, more for `python-ldap`, which has no wheel and is compiled. To tell LeanPython from CPython, look at `sys.implementation._leanpython` or `sys.version`; its `.pyc` files have a name of their own (`leanpython-312-3`).

### Packages with native code

Each is checked with the program of its name in `tests/packages/`, whose output must equal the one recorded from CPython, with PyPI's wheel and compiled from source. The last column is about the package's own test suite:

| Package | Wheel | From source | Its own tests |
| --- | --- | --- | --- |
| markupsafe | works | works | all pass |
| python-ldap | no wheel on PyPI | works | all pass |
| Pillow | works | works | 5583 pass, 141 skipped, none fails, as with CPython |
| cffi | works | works | 1958 pass, 103 skipped, none fails |
| greenlet | works | works | 172 run, 1 or 2 fail: a greenlet left unfinished by a thread that has ended keeps about 600 bytes ([why](tests/packages/PACKAGES.md)) |
| gevent | works | works | 2174 run, 1 fails that passes with CPython: it is slower than its limit of 0.2 s (in some passes, two more find a greenlet that an earlier test still holds) |
| lxml | works | works | all 2036 pass, in one process |
| cryptography | works | works | 4627 pass, as with CPython |
| psycopg2 | works | works | 748 of 749 pass, as with CPython |
| numpy | works | works | 48,157 pass (CPython: 48,158 on the same machine), 1 failure of our own |

The failure of numpy (`test_iter_object_arrays_conversions`) counts the references of an integer, which has no count here.

**Beyond these ten**, 133 widely used packages (a list of our own, not a measured ranking) were installed from PyPI, each followed by one real use whose output is compared with CPython's: all 133 gave the same output on commit `85c881c`, `pandas`, `scipy`, `scikit-learn`, `matplotlib`, `pydantic`, `PyYAML`, `orjson`, `aiohttp`, `SQLAlchemy`, `bcrypt`, `protobuf`, `black` and `mypy` among them. `soupsieve` is checked with `beautifulsoup4`, without which it cannot be imported. One use is a short program, not a test suite. Known not to work: `numba`, for two [known faults](#known-faults) of ours. The table of the 133 packages is [tests/packages/PACKAGES.md](tests/packages/PACKAGES.md); `tests/packages/many.py` makes it again.

`multidict`, on which `aiohttp` rests, passes its whole suite, 4,833 tests, as with CPython (`tests/packages/results/a62121e8`, which has `pandas`, `gevent` and `greenlet` too: [what differs](tests/packages/suites.txt)).

The whole suite of `pandas` (417 files, without the tests marked slow, network, db or single_cpu) was run on commit `7234f46`: 414 files give CPython's counts, 75,231 tests pass, none crashes. 7 tests fail that pass with CPython: they want two NaNs made apart to differ for `is`. The third file skips 4 tests for want of `psycopg2` on that machine. The false `ChainedAssignmentError` of `85c881c`, which ordinary programs got too, is corrected.

The C API is recent: programs that do more than these checks may still find a function that is missing (the import then fails with `undefined symbol`) or wrong.

`tests/packages/pip.sh [package ...]` does what a user does: a new virtual environment, `pip install` from PyPI, then the program of each package. `tests/packages.sh` checks all this, and compiles the packages (or, with `MODE=wheel`, installs the wheels) listed in `tests/packages/matrix.txt` (it needs PyPI; on Debian, `libpq-dev libxml2-dev libxslt1-dev libjpeg-dev libtiff-dev zlib1g-dev libldap2-dev libsasl2-dev libev-dev`, and Rust for `cryptography`).

## Embedding the interpreter in a C program

Programs written in C can embed the interpreter (`Py_Initialize`, `PyConfig`, `PyRun_SimpleString`, `Py_RunMain`, `Py_FinalizeEx`…). The libraries for that are a separate target, since most users do not need them:

```bash
tools/libpython.py                                    # after lake build; needs binutils
lake exe leanPython -m _dev install /opt/leanpython   # now also lib/libpython3.12.so, python3-embed.pc
gcc $(/opt/leanpython/bin/python3.12-config --cflags --ldflags --embed) host.c -Wl,--allow-shlib-undefined -Wl,-rpath,/opt/leanpython/lib
tests/embed.sh /opt/leanpython/bin/python3.12-config  # check
```

- `libpython3.12.so` (46 MB) loads Lean's own shared library, `libleanshared.so` (246 MB), installed next to it: Lean's static runtime is compiled for programs only.
- On macOS there is `libpython3.12.dylib` only, with `libleanshared.dylib`; the option `--allow-shlib-undefined` is not needed.
- `libpython3.12.a` (in `python3.12-config --configdir`) needs nothing but the C library. Link with `-Wl,--gc-sections`, which leaves the Lean compiler out (programs of 60 MB), and with `'-Wl,--export-dynamic-symbol=Py*' '-Wl,--export-dynamic-symbol=_Py*'`: extension modules look for the C API in the program.
- Several interpreters: `Py_NewInterpreter`, `Py_NewInterpreterFromConfig`, `Py_EndInterpreter`, `PyInterpreterState_GetDict`, data shared between interpreters. `PyInterpreterConfig_OWN_GIL` is accepted, but all interpreters share one lock.
- `PyConfig` and `PyPreConfig`: all fields are read, and written with what was settled; the start may be made in two parts (`_init_main = 0`, `_Py_InitializeMain`), and again after `Py_Finalize`. The seed of the hashes may be in `PyConfig` or in the environment, until the start; the first one stays for the life of the process, as in CPython. One order is refused with an error: a seed in `PyConfig` after a function that had to start Lean before the interpreter (`Py_GetPath`, `Py_GetProgramName` and the like, `Py_EncodeLocale`, `PyMem_SetupDebugHooks`, `PyFile_SetOpenCodeHook`, `Py_AtExit`).
- A program that has a `home`, or that stands beside a `pyvenv.cfg` or a `pybuilddir.txt`, gets the places that CPython's `getpath.py` finds: `sys.prefix`, `sys.exec_prefix`, `sys._base_executable`, `sys.path`. The library is read there. If no entry of `sys.path` holds one, where CPython would stop, the library of the binary follows. After `Py_Finalize` the next start keeps the home, the name of the program and its places, as in CPython. For the command `leanPython`, `PYTHONHOME` changes `sys.prefix` but not where the library is read.
- Of the 71 tests of `test_embed`, none fails on Linux (4 are skipped, as with CPython). With `_testembed` linked with `libpython3.12.a`, 2 fail, `test_init_pybuilddir` and `test_init_pyvenv_cfg`: they copy the program alone to another directory, where CPython still knows the `PREFIX` that it was compiled for, and our library knows none. A static program that stands anywhere below an installation finds it.

To run `test_embed`: `tools/libpython.py`, `-m _dev install PREFIX`, then CPython's `Programs/_testembed.c` compiled and linked with `PREFIX/bin/python3.12-config --embed`, placed in `PREFIX/bin/Programs/`, a file `PREFIX/bin/pybuilddir.txt` as in the directory of a build, and `test_embed` run by `PREFIX/bin/python3.12`.

## What has been done

What changed since the project was taken over, in short, then by subject.

| | In April 2026 | Now |
| --- | --- | --- |
| Lean | 4.29 | 4.37.1 |
| Execution | a walk over the syntax tree | compiler to an intermediate form, kept in a cache; CPython's bytecode when it is asked for |
| Standard library | about twenty modules, rewritten for leanSpec | CPython 3.12.16's own library, over modules written in Lean where CPython has C |
| Garbage | reference counts only: no `__del__`, no `weakref`, cycles never freed | reference counts, finalizers, weak references, and a collector for cycles |
| Packages | a stand-in for `pydantic` | `venv`, `pip`, `setuptools`, `wheel`, and the packages of PyPI |
| Packages with native code | none | they load unchanged: `numpy`, `lxml`, `Pillow`, `cryptography`, `gevent`, … |
| Use from C | none | `Python.h`, `libpython3.12`, `python3.12-config` |
| Reference for the tests | expected results written by hand, and nineteen programs of leanSpec | CPython 3.12: its own test suite, and recorded outputs |

### A new interpreter core

- About 78,000 lines of Lean, in `LeanPython/VM/`. The first engine was replaced by a new one: tokenizer, parser, symbol tables, compiler to an intermediate form, evaluator and object model, each written after CPython's sources. The files of the first engine are kept, but nothing imports them.
- The build moved to Lean 4.37.1.
- CPython 3.12.16's own library replaced the earlier rewrites. It is taken unmodified and embedded in the program.
- About fifty groups of modules that CPython writes in C are written in Lean: numbers and containers, `io`, `re`, `datetime`, `decimal`, `pickle`, `asyncio`, `json`, `csv`, `struct`, hashes, compression (zlib, bzip2, LZMA), text encodings with the East Asian ones, the Unicode tables, sockets, signals, threads, XML, and more.
- Reference cycles are collected. A finalizer runs when the last reference goes: what a function leaves is finalized before its caller goes on, from its first variable to its last (`tests/conformance/finalizer_order.py`; [some differences](#known-limitations) remain). A weak reference to a bound method lives as long as something holds the method. Counts of objects alone decide when a collection comes, so a program is collected at the same points each time that it runs. `gc.callbacks` hears of every collection.

### Bytecode, tracing and `.pyc` files

- Code objects have CPython's bytecode, line and exception tables, and constants. `marshal` reads and writes CPython's format, and code that comes without a source runs from its bytecode.
- Tracing and monitoring run that bytecode, so their events, `f_lasti` and jumps are exact, `opcode` events included.
- Specialized instructions and their caches (`dis.dis(f, adaptive=True, show_caches=True)`) come from what the code met while it ran, with CPython's counters, forms and versions of types, functions and dicts. They are shown and never give a result: what runs is always the general operation.
- `.pyc` files are written on import. Compiled trees, which start faster, are kept in `~/.cache/leanpython`. A `.pyc` file ends with a hash of its contents and one of its source: the tree is used only if both agree, so a file that somebody made or changed runs as it is, in every process. The files are named `*.leanpython-312-3.pyc`; those of earlier versions are ignored.

### Memory tools

- `tracemalloc` says which line made the objects that are alive, and how much memory C code holds, which is counted exactly. A program that does not start it pays next to nothing (0.2 % at most on a loop of `x += 1`). While it runs, each object made costs about 4 µs more (1 to 2 µs in CPython). An object is counted once, for the size that `sys.getsizeof` gives when it is asked for and for the line that made it, where CPython counts blocks of memory: the items of a list go to the line that made the list, not to the one that made it grow last. Not counted: numbers, small ones or not, constants, temporary objects inside a native function, and what the interpreter keeps for itself (compiled code, names). The peak is known to about 3 %.
- `gc` answers as CPython does where the collector allows it: `gc.callbacks`, `gc.get_stats()`, `gc.is_tracked`, `gc.freeze`, objects finalized by `tp_del`. The [differences left](#known-limitations) come from a collector without generations.
- `PYTHONMALLOC=debug` adds CPython's checks to the memory that C code asks for, and `LEANPYTHON_GCCHECK=1` compares each collection with a complete search of the memory. An object of Lean asked for by its address after its end stops the process with a message; `python3 tests/freed.py OUT` makes an interpreter that stops at any reference counted in a block that was given back, which else shows by chance, later and elsewhere.

### The C API and native packages

- The C API is written in Lean with the exact binary interface of CPython 3.12: types and slots, vectorcall, buffers, capsules, weak references, `datetime`, threads and their states, the memory allocators, the collector (`tp_traverse`, `tp_clear`), frames, and the private functions that Cython, pybind11 and greenlet use.
- Headers, build variables, `python3.12-config`, `libpython3.12` and the embedding functions make up for `python3-dev`.
- Ten packages (table above) run and are compared with CPython on the values that they compute. An early version loaded numpy but gave wrong values without a message; since then a package counts as working only if its output equals CPython's.
- Objects given to C keep their address as long as they live. Crossings between C and Lean no longer get slower with the number of lists and dicts that C knows: `a + a` on small numpy arrays went from 121 µs to about 10 µs.
- `pip` installs the binary wheels made for CPython 3.12. Trying the most downloaded packages found faults that the first ten did not show, and they are corrected: `multidict` (so `aiohttp`) and `protobuf` crashed, `packaging`, `filelock`, `platformdirs` and `virtualenv` found an empty `__spec__`, and our replacements of third-party packages were seen where the real ones were not installed.
- Whole test suites found what short programs did not: `greenlet` crashed when a greenlet that waits was in a cycle, or when its thread was over; a weak reference to some objects of C (`Py_TPFLAGS_MANAGED_WEAKREF`) died before the object; the result of a future was lost in coroutines of Cython; a package that has both machine code and its source (mypyc) ran the source. All are corrected, with a small program in C for each in `tests/capi`.
- Several interpreters live in one process, from C and from Python (`_xxsubinterpreters`, and the queues of `_xxinterpchannels`). Each has its own `sys`, `builtins`, modules, codecs, warnings, limits, hooks, finalizers, pending calls and collector settings, and starts in the state in which the first one did: this was compared for every module of the library. What belongs to a thread (trace functions, `sys.set_asyncgen_hooks`, `sys.set_coroutine_origin_tracking_depth`, the running event loop, context variables, the lock that `Thread.join` waits for…) belongs to it in one interpreter. An attribute given to a class of a built-in module, such as `binascii.Error`, belongs to one interpreter too. Extension modules that were not made for that are refused where CPython refuses them. A program with one interpreter pays nothing measurable. `tests/cells.py` fails when a global variable of the interpreter is classed neither as common, nor as one per interpreter, nor as one per thread in each.
- In Lean, a step written inside a condition (`a && (← step)`) runs even when `a` is false. Reads of memory that a condition was meant to prevent were found and corrected, one of which gevent met all the time, and later a tuple that C code fills again and again kept one reference to each item it had held. `tests/reads.py` refuses such code in the C API, and in the whole interpreter where the step can run Python code: 13 more places were corrected (sets of different sizes were compared with `__eq__`).
- Objects end at the moment when C code releases them, in the middle of its call, as in CPython; 93 tests of `multidict` check it, and pass now.
- Classes of C can have several bases and rest on `weakref.ref`, and are called through their own `tp_vectorcall`. As in CPython, an object is made by the `tp_new` of the class that gives it its shape, and every built-in `__new__` checks the class that it is given: `object.__new__(dict)` says to use `dict.__new__`.
- Watchers of dicts, functions, code objects and types work; the differences are [below](#known-limitations).
- A cycle that goes through blocks of C alone is freed (a function in its own closure, or a list in itself, given once to C code): Odoo's tests kept 183 MB so. A class that C code has seen ends too, with its type.
- C code that goes through a list with an iterator takes the same time for each item, whatever the length: 80,000 items took 5 s.
- `encodings` and the few other modules that CPython loads before a program starts are found even when the program has replaced `sys.path`.

### Speed

The mean over 64 programs went from 3.34 times CPython's instructions to 2.88 within the day of 23 December. The main steps:

- Compiled code is cached, which divides the time to create a virtual environment and to start `pip`.
- Attribute access, calls, loops, exceptions and generators take far fewer instructions than in the first version of the new core. Generators in the last round: a plain loop 5348 → 3441 instructions a value, inside a `with` block 4844 → 2086.
- Creating an instance of a class without `__init__` went from 4185 to 2241 instructions, of a subclass that calls `super().__init__()` with three attributes from 14,841 to 10,508. `str.replace` with a replacement of another length, 50,000 times in a text: from 11 ms to 1.4.
- Deleting and setting again 20,000 keys of a dict went from 5.3 s to 0.05 s, 20,000 `heappop` from 757 to 66 ms.
- A garbage collection looks only at what changed since the last one: about 25 → 5 ms in a program with `asyncio` loaded, 210 → 12 ms with a million objects. `LEANPYTHON_GCCHECK=1` compares each collection with a complete search; it stopped at one mistake (what a suspended generator had let go of), since corrected, and finds no difference on the programs of `tests/conformance`.
- The memory allocator of Lean sometimes fell into a slow mode, in which it took a new page for each object of a loop: a program made for that took 1298 pages, now 216. The thread that loads the shared `libpython3.12.so` does not get this correction.
- The bare start went from 154 to 52 million instructions (CPython: 47): constants of hashes, names of OpenSSL's errors and the table of documentation are made when something asks for them, and `site` runs once.
- Reading a text file by lines takes 24 % fewer instructions with a loop and 41 % fewer with `readlines`; `heapq` on tuples that hold floats, 23 % fewer. `int(text, base)` no longer goes through lists for short numbers, of which `re` reads many when it compiles a pattern.
- `hashlib.pbkdf2_hmac` and `hashlib.scrypt` use OpenSSL when the system has `libcrypto.so.3`, as CPython does, and our own code otherwise: 50,000 rounds of SHA-256 went from 277 to 63 ms, where CPython took 48 on the same loaded machine. `pbkdf2_hmac` with `shake_128` ran for ever; it raises `ValueError`.

### Checks

- CPython's test suite runs from `./test_cpython.sh`, including the tests reserved for CPython itself, and says what it skips.
- Theorems in Lean speak of the very functions that run a Python program, not of a model beside them: calls, branches, loops, exceptions, lists and dicts of a small part of the language. What C does is a hypothesis of each: [docs/kernel.md](docs/kernel.md).
- Programs in `tests/conformance`, `tests/capi` and `tests/packages` are compared with outputs of CPython 3.12. They pass before each change comes to this branch.
- 3000 random generators and coroutines, driven at random (`next`, `send`, `throw`, `close`, dropped at any point), show the same values, variables, tracebacks and finalizers as in CPython, when a collection follows each drop: `tests/conformance/generators_random.py 0 3000`.
- CPython's whole suite (669 parts) was run in rehearsal of the final check, twice, the second time with the compiled code of the first: no crash, and each difference has its reason. Part of it was then run without the rights of root and with real locales, which nobody had done here: the format code `n`, `localeconv`, `strftime` and the encoding of files did not follow `setlocale` entirely, and `tests/locales.py` now compares them with CPython on 21 locales.

## What remains to be done

The final version is measured ([above](#status)). What is known and not corrected is here and in the [known limitations](#known-limitations); the two subjects without an end, speed and the remaining differences from CPython, [go on](#continuous-work) in two sessions of their own.

### Known faults

- **The shared `libpython3.12.so`**: the thread that loads it, usually the main one, keeps the slow mode of the allocator described [above](#speed). Other threads do not have it. The one correction that we tried changed nothing, and the reason is not known.

- **The memory of a long-lived server.** At the end of Odoo's tests of `website` (three quarters of an hour with a browser), the server has 881 MB where CPython has 543, for 388,709 objects against 269,572; the objects of Odoo that were counted are as many in both. Until 25 December it grew to 2.2 GB of addresses, over Odoo's limit of 2,560 in the end: the collector came too late in a big heap, its search found no room near the limit, and a cycle that C code had seen was never freed. The heaviest group now, `sign` of Enterprise, maps 2,190 MB of the 2,560.

### Order of the work

1. ~~Packages of PyPI, corrections of the C API, last round of speed.~~ Done.
2. ~~**Code freeze**: only corrections of regressions after that.~~ Done on 24 December 2026: `acc1534`, opened again for the faults that Odoo showed, then `ed43d48`.
3. ~~Final check on the frozen version, correction of what it finds, and the check again.~~ Done on 24 and 25 December: all of CPython's suite, with an explanation for each failure; the ten packages with native code and 133 others; the tests of this repository and of leanSpec; the 64 programs of the speed measure, on a machine that does nothing else; a build from a fresh clone; Odoo, with its own tests. Several versions were measured, because each measure found something that the one before had not: [JOURNAL.md](JOURNAL.md) says what.
4. ~~The tests of Odoo Enterprise.~~ Done on 25 December.
5. ~~This page brought up to date with the final figures.~~ Done. What was not done by then is in the known limitations, with its reason, or in the continuous work.

### Continuous work

Two subjects have no natural end. They do not hold the freeze, and they go on after it, version after version. Their lists, in order and with measures: [docs/next-speed.md](docs/next-speed.md) and [docs/next-language.md](docs/next-language.md).

- **Speed**: generators and coroutines (still 4 to 6 times CPython's instructions), `tokenize`, `pickle`, text files, start of child processes, installation of packages from their sources, calls between Python and C. Each step is measured in instructions on the same 64 programs, and must not slow the others down.
- **Remaining differences from CPython**: the failures that the final check will list, among them those of `test_finalization`, `test_descr`, `test_marshal`, `test_dict` and `test_exceptions`, and what users report. Each one is either corrected, with a test, or explained in the known limitations.

## Known limitations

Differences from CPython on this branch. Some of them are [being worked on](#what-remains-to-be-done). As a rule, what is not supported raises an exception; it does not return an invented result.

- Programs run on an evaluator over a tree. `co_code`, `dis` and `marshal` give CPython's bytecode, and code that is traced or monitored runs it.
- Specialized instructions (`dis.dis(f, adaptive=True)`) come from bytecode that really ran, three to five times slower than the tree, so only observed code has them: what is typed at the prompt, and the functions made after the compilation of a program that names `_co_code_adaptive` or passes `adaptive=`. The library, and code that ran before, show the bytecode as it is before its first run; a copy that the program makes (`f.__code__ = f.__code__.replace()`) counts as its own code. `-X adaptive`, or the environment variable `LEANPYTHON_ADAPTIVE=1`, observes everything from the start. The caches decide what is shown, never what is computed; versions and indexes in them are those of this interpreter.
- On macOS, a thread that C code made has 512 KB of stack: Python raises `RecursionError` there at about 400 calls, CPython after 800. `nis` is absent.
- Threads are system threads, but one at a time runs Python code, as under CPython's GIL.
- When the system refuses memory (`ulimit -v`, `resource.RLIMIT_AS`), a big request raises `MemoryError` within the statement, as in CPython. For small objects it is raised before the next statement: the statement that found no memory ends with its right value, on memory kept aside for this ([how](docs/runtime.md)). A single allocation above a sixteenth of the limit, in a function that does not try the size first, still ends the process. So does, in the end, a program that catches `MemoryError` again and again and frees nothing: each time takes a part of what is kept aside. One call of a built-in function that takes all the memory item after item (`set`, `dict.fromkeys`, `str.split`, `itertools.tee`…) raises `MemoryError` too (`tests/conformance/memory_calls.py`). `gc.collect()` may raise `MemoryError` where CPython's succeeds: its search takes 8 to 16 bytes for each block of the heap, and is not made without them; under a limit, a collection comes by itself while there is room for it. A collection needs memory, so cycles made faster than collections come may end in `MemoryError` where CPython goes on: with 400,000 instances, or 200,000 objects of an extension, and 120 MB left under the limit, a loop that makes cycles of 10 KB does. Objects made by an extension take more addresses than in CPython: a million instances of a class derived from a list type written in C, one in the other, need about 1,300 MB, CPython about 500.
- Several interpreters of one process share one lock, also when they ask for their own: they never run Python code at the same time. They share the built-in types, as in CPython, and interned strings: `sys.intern` of equal texts gives the same object in all of them. `PyInterpreterState_New` alone fails, for an interpreter is made and ended as a whole.
- CPython's own test modules (`_testcapi`, `_testinternalcapi` in part, `_xxtestfuzz`) are absent, and `nis`, which needs `libnsl`.
- C API: `pyexpat.expat_CAPI` is absent, for the parser here is not the expat library. `PyUnstable_GC_VisitObjects` does not see a list that only C code holds. `Py_REFCNT` in C counts the references of C code only: it is not what `sys.getrefcount` says. `id()` of a text or a number is not an address that C code can use: only `_ctypes.PyObj_FromPtr` knows those of texts, of bytes and of the integers from -5 to 256, and raises `ValueError` for one where nothing of the kind lives any more. `PyMem_SetAllocator` changes the memory that C code asks for, not that of Lean's values. The allocator of a program is all the same asked for a block when an instance of a class written in Python is made and when a source is compiled, and `MemoryError` is raised if it refuses; for the rest (lists, texts, numbers, calls) it is not asked. `PyObject_SetArenaAllocator` keeps what it is given for `PyObject_GetArenaAllocator`, but asks nothing of it: objects do not live in arenas here. CPython's parser compiled into an extension module works (`_PyArena_*`, `_PyToken_*`…), its compiler does not: `_PyAST_Compile` raises `NotImplementedError`, and `_PyCompile_*` are absent. Of the structure `_PyRuntime`, C code finds the constant objects (`_Py_ID(x)`, small ints…), the settings and the first interpreter; everything else in it is zero, as is `PyInterpreterState`, and a text of `_Py_ID` has another address than the interned text that is equal to it. `_PyRuntime` is absent on macOS.
- `sys.getsizeof` gives the sizes of this interpreter, not CPython's, for lists and instance dictionaries whose table CPython rounds up, bytearrays that have grown (the room is the real one), texts whose UTF-8 form CPython has kept, and instances of subclasses of `OrderedDict` with `__slots__`. Dicts have one form of table, where CPython shares the keys between instances: the size of a `__dict__` does not change when it stops being shared.
- `gdb` shows the functions of Lean and C, not the frames and values of Python: CPython's `python-gdb.py` reads structures that this interpreter does not have.
- `perf` cannot show Python functions: `sys.activate_stack_trampoline` raises `ValueError`, as on platforms without that support (`-X perf` changes nothing).
- A function that is already running when tracing or monitoring begins gets no `INSTRUCTION` or `opcode` events, unless its code itself names `settrace`, `set_trace`, `set_events` or `breakpoint`, or calls by name a function that does and that stands before it in the same file, or it was loaded from a `.pyc`, has not run often yet, and the cache of compiled code (`~/.cache/leanpython`) holds nothing for that source.
- `tracemalloc` gives an object to the line of the operation or the call that made it, but a display that makes a list or a dict within a longer statement may count for the line where the statement goes on.
- The library in the binary is found by a finder of its own, which is not `FileFinder`. With `LEANPYTHON_LIB` the frozen modules are those of its directories. `-v` and `-X importtime` say nothing of the modules loaded at the start. The library is not below `sys.prefix`: `sysconfig.get_path("stdlib")` is the directory of `os`, as in CPython, but `get_python_lib(standard_lib=1)` of setuptools joins the prefix and `lib/python3.12`, where there is no library. Conversions between integers and text call `_pylong` only where a program replaced its functions.
- C code may replace the evaluation of frames (PEP 523, `_PyInterpreterState_SetEvalFrameFunc`). It gets a true `_PyInterpreterFrame`, made for the call: code, namespaces, arguments and variables, which it may change before it calls `_PyEval_EvalFrameDefault`. `NotImplementedError` is raised for what has no counterpart here: a frame evaluated twice or made by the C code itself, another code object or other namespaces put in the frame, a variable set that has no value yet, a cell put in the place of an argument, another value sent to a generator, the frame of a generator never given to `_PyEval_EvalFrameDefault`, and a function set for another interpreter than the running one. The stack of a generator that goes on shows only the value sent. While a function is set, calls take a slower way; without one nothing is slower.
- For C code, version tags of types are given when something asks for them, not at the same moments as by CPython's cache of attributes. The instances of a class that a `class` statement made do not leave the garbage collector when C clears the flag of the class: C sees a copy of such classes. Memory comes from `malloc`: `PYTHONMALLOC=pymalloc` changes nothing, the `debug` values add CPython's checks.
- Watchers of dicts, functions and code objects (`PyDict_Watch`, `PyFunction_AddWatcher`, `PyCode_AddWatcher`) are called as by CPython, with these differences:
  - the end of an object is told before the next statement, not at once. A dict that ended is shown empty; a function or a code object has only the name that it was made with (and its file and line for code);
  - a write to a watched dict costs in proportion to its size; the others cost what they did;
  - `MODIFIED` gives the key that the dict has, not the equal one that was just written;
  - two equal numbers or texts are one object here: writing an equal value again tells nothing, where CPython tells if it is another object;
  - `update` from the `__dict__` of an object tells one `CLONED`, CPython each key;
  - an attribute that gets the value that it has already is not told; CPython tells it from specialized code;
  - an attribute that the object did not have is told `ADDED`; CPython tells `MODIFIED` if another object of the class had it (their dicts share one table);
  - a dict copied into an empty one is told `CLONED`; CPython tells each key if the table of the first is larger than it needs (texts first, then a key of another type);
  - the `CLEARED` that CPython's collector sends for some cycles is not told;
  - the functions that CPython makes for itself (generator expressions, the run of a module, type parameters) are not told.
- `is` and `id()` go by the address of the object of Lean, for every type ([docs/identity.md](docs/identity.md)). What still differs from CPython: the table of interned texts is one for all interpreters of the process, where CPython has one for each (`test_subinterp_intern_dynamically_allocated`).
- `fork` waits for the threads that are ending (a tenth of a second at most), because Lean's allocator and its list of tasks do not repair their locks in the child. One case is left, never seen so far: a thread that takes a new region of memory from the system, outside of Python code, at the moment of the copy. The child may then wait for ever.
- What a value held ends in CPython's order (the values of a dict and the attributes of an object from the first to the last, the items of a list from the last to the first), and a weak reference beside its object has its callback, when a program lets the value go in one of these ways: the end of a function, also by an exception, the end or the drop of a generator and what it handled, `del x`, another value given to a variable or an attribute, an item that a list, a dict or a set loses, a result that nobody takes, the end of an object that was finalized. Elsewhere all goes from the last to the first, and all is released before the first callback: a value that only the call of a built-in function held (`len([a, b])`), a value more than 100 levels deep, one that stands twice in the same container.
- The dict that an object had before `x.__dict__ = d`, when a program still holds it, keeps what is in `d` alive too, until it goes. A weak reference lives as long as the object's `__dict__` when a program took that dict before the object had any weak reference, and still holds it.
- What only a part of an expression held is finalized before the next call or statement, not before the next operation: where `__del__` adds 1 to `n`, `A().x, n` gives the old `n` here and the new one in CPython (and with `-X adaptive`).
- What the last statement of a generator released before its end is finalized once the generator is left, and not before: a finalizer that looks at its caller, or a `ResourceWarning`, names the line of the caller.
- Generators nested 20,000 deep, as `json` makes them for a list as deep as that, take 2 to 6 minutes before the `RecursionError`, against 3 to 11 seconds with CPython: a value goes through every level, and a level costs eight to nine times CPython's instructions. Ordinary depths do not feel it.
- The cyclic garbage collector has no generations: every collection finds all the garbage, whatever the generation asked, though it looks again only at what changed; `gc.callbacks` and `gc.get_stats()` give generation 2 to those that nobody asked for. An object that a collection found alive is an old one for `gc.get_objects(generation=n)`. New objects are counted by 1,024: after `gc.set_threshold(1)` a collection does not begin at the very next one. Collections come after 200,000 new objects or more, in proportion to what there is to look at, or when the memory of the process has doubled and grown by 256 MB (counts decide otherwise, so that a program below that is collected at the same points each time that it runs), sooner after `gc.collect()` and `gc.enable()`, or as `gc.set_threshold` says, though less often when there is much to look at; the first of its three numbers alone counts. The number that `gc.collect()` returns, and `gc.callbacks` hears, counts lists, dicts, sets, tuples, functions, classes and instances as CPython does, but not everything that CPython allocates beside them (the frames of a traceback, the iterators inside others); `gc.get_stats()` counts what the interpreter allocated for the collections that nobody listened to.
- Called from a program in Lean (`LeanPython.Interpreter.interpret`), the interpreter collects no cycles, since that program may have threads that count references to objects of the same heap: `gc.collect()` and `tracemalloc.start()` raise `NotImplementedError` there. One program runs at a time; a second call waits.
- On macOS, the Lean runtime starts threads of its own and opens descriptors (3 to about 10) before the program: files opened by a program get higher numbers than under CPython, and a program that lists its descriptors sees them. On Linux the program `leanPython` has neither; a program that embeds `libpython3.12` still has them.
- The number that C code reads in `ob_refcnt` counts C's references only (`sys.getrefcount` counts all of them): a check in C that relies on it can miss that a second Python name holds an object.
- `id()` of a class is the address of its type, as in CPython, but `hash()` of a class is made from another number: `hash(C) == id(C) >> 4` is false. The first `id(C)` takes 1 KB, given back after the class ends.
- A type made by an extension (also with `PyType_FromSpec`) never ends; CPython frees a heap type that nothing refers to any more. Classes written in Python end, also those whose metaclass is written in C, whether C code has seen them or not; one that it has seen takes 3 KB more while it lives.
- `sys.getrefcount` counts the references that Lean counts. It does not see that the compiler made a text immortal (`getrefcount("abc")` is 4294967295 in CPython, a small number here). In `for a, b in zip(x, y)` or `enumerate(x)` no tuple is made: the count of `b` is one less than in CPython, where the tuple holds it (one test of numpy counts it, `test_item_selection.py`).
- A greenlet that is dropped while it waits, after the end of its thread, never gives back what its local variables hold: so it is with CPython, but for the variables of a function that calls no other. This interpreter keeps about 0.6 KB more for each.
- C code that writes into a tuple, a text or bytes that the program holds already, which the C API forbids, changes only what C code sees.
- An object of a built-in type that C code makes in its own memory, static or from `malloc`, is read when it is a `float`, `int`, `complex`, `bytes`, `str` or `tuple`; another type raises `NotImplementedError`. A few ways to make one are not seen, and give a wrong value ([Capi/README.md](LeanPython/VM/Capi/README.md), known limits).
- An argument whose name is an instance of a subclass of `str` with a hash or an `__eq__` of its own is accepted by built-in functions and constructors that know the text of that name; CPython refuses it, or does not see it, where C code looks the name up in a dictionary (`int("10", **{K("base"): 2})`). Functions written in Python, dicts and extension modules ask such a name, as CPython does.
- `socket` has every family of addresses of Linux but Bluetooth, which CPython has only when it is built with BlueZ's headers.
- When a cycle is garbage, its parts are emptied in an order that is not CPython's: a finalizer called meanwhile can find `None` where CPython still has the function, or the reverse.
- The slots of a built-in type can be written at the address `id(int)` through `ctypes`, but this interpreter does not read them: `forbiddenfruit`'s
  `curse(int, "__add__", …)` changes nothing, without an error. Methods and attributes written in the dict of the class do work, through `id(cls.__dict__)` or
  `gc.get_referents(cls.__dict__)` (Odoo, `forbiddenfruit`); the change is seen at once, where CPython may wait for `PyType_Modified`.
- `id()` of a new object is seldom that of the one that has just ended, because the allocator does not give memory back at once.
- The cyclic collector waits longer than CPython's before it looks: a process may take twice the memory that it had after the last collection, and 256 MB. A program that only makes cycles of 10 KB goes up to 360 MB, CPython to 16; the memory comes back. A smaller bound will be looked for after the final check.
- An object that CPython keeps in a cycle with a traceback until its next collection may be finalized earlier here, when it is dropped.
- `lean_multisig_py` (native XMSS aggregation, in Rust) is not in the binary, which holds only a placeholder that raises: 29 of leanSpec's tests fail until the real one is installed, as they do under CPython. It runs here unmodified (see [Testing](#testing)).

## Performance

<!-- speed.py figures -->

LeanPython is slower than CPython 3.12. It takes **2.8 times** the processor time (2.9 on `5c54401`, on another machine: a part of the difference may come from it), and **2.30 times** the instructions, which hardly depend on the machine's load: geometric means over 64 programs, version `e30da26`, measured on 25 December 2026. The CPython of all these comparisons is 3.12.13, built with `--enable-optimizations --with-lto --enable-bolt`. Nothing else ran on the machine. Instructions serve to follow the progress: 3.34 on `4af8d7a`, 2.94 on `0473b62`, 2.88 on `334b1d7`, all on 23 December, 2.85 on `f033321`. Each program starts just after a full garbage collection, which is not counted, in both interpreters: the collections counted are those that its own allocations cause. By kind of program, against CPython (mean, then the least and the greatest):

| Kind of program | Time | Instructions |
| --- | --- | --- |
| Sorting, very large integers | 0.39 (0.19 to 0.57) | 0.41 (0.15 to 0.82) |
| Regular expressions, `textwrap` | 1.2 (0.19 to 5.7) | 1.1 (0.19 to 5.9) |
| Compiling and `exec`, creating classes, splitting, joining and replacing text, slices, large bytes and integers, named tuples | 1.4 (0.72 to 2.5) | 1.2 (0.85 to 1.7) |
| Sets, counters, dicts, `groupby`, `lru_cache`, sorting with a key, garbage collection | 1.7 (0.31 to 5.8) | 1.9 (0.55 to 3.9) |
| `%` formatting, f-strings, `str.format`, `json.dumps`, base64, SHA-256, encodings, random numbers | 3.8 (2.1 to 7.2) | 2.7 (1.6 to 3.9) |
| Reading text files, `csv`, `json.loads`, `datetime`, `struct`, `pickle` | 4.5 (2.3 to 7.2) | 3.4 (2.0 to 4.9) |
| Small loops in Python: matrices, queens, `shuffle`, `heapq` | 5.0 (4.7 to 5.3) | 3.9 (3.6 to 4.4) |
| Modules in pure Python: `ast`, `tokenize`, `inspect`, `dataclasses`, `enum`, `difflib`, `copy`, `json` with `indent`, `pickle` | 5.6 (3.1 to 9.4) | 4.1 (1.9 to 6.8) |
| `itertools.chain` and `product` | 6.0 (4.9 to 7.3) | 4.6 (3.9 to 5.3) |
| `decimal` | 9.0 | 6.0 |
| Generators and coroutines, for each value (7 programs that are not among the 64) | | 4.8 (1.7 to 8.5) |
| The first garbage collection with `asyncio`, `unittest` and `json` loaded | 5.5: 26 ms against 4.6 | |
| One more collection when nothing has changed | 0.61: 0.98 ms against 1.6 | |
| A second interpreter that imports `asyncio`, made and ended | 2.4: 96 ms against 41 | |
| Calls between Python and C: `a + a` with two small numpy arrays | 5.5: 2.2 µs against 0.40 | |
| An instance of a Python class based on a class in C (`greenlet`) | 19.9: 2.3 µs against 0.12 | |
| `a + a` with a million elements, where the work is in C | 0.94: 0.59 ms against 0.63 | |

| Memory at most | Against CPython |
| --- | --- |
| An empty program | 4.4: 47 MB against 10.7 |
| Small objects: trees, tuples, numbers, a dict | 3.9: 54 MB against 13.9 |
| Objects of many sizes, made and dropped in disorder | 2.4: 156 MB against 66 |
| Objects of several threads | 3.9: 93 MB against 24 |

- **Start**: 14 ms against 10 for an empty program (1.7 times the instructions), 112 against 54 with `asyncio`, `unittest` and `json` imported.
- **Installation**, in seconds: `python -m venv` 1.4 against 1.6; `pip install --no-binary :all: markupsafe`, which builds `setuptools` too, 6.9 against 2.6; the same again, with the wheel that `pip` kept, 0.98 against 0.39.
- **Passwords**, in milliseconds: PBKDF2 with SHA-256, 87,000 rounds, 18.1 against 11.1; `scrypt` with n = 16,384, 35 against 29. With OpenSSL in both.
- **leanSpec** (measured on `5c54401`), in processor time, `xmss/test_interface.py` (11 tests), whose functions `numba` compiles under CPython. With our replacements, where they run as they are: 57 s. With the packages of PyPI: without `numba`, 117 s against 10.6; with it, CPython takes 7.1 s the first time, when it compiles, and 3.1 afterwards. LeanPython failed with it when this was measured; it works since (0.68.1), and took 27 s against 8 on a loaded machine, with the code that `numba` had compiled before: a compiled function costs about the same (31 µs against 24), and the rest is in leanSpec's own objects (16 `Fp` take 118 µs, 15 in CPython). The 722 tests of its types: 0.96 s with our replacements, 7.8 s against 2.4 with the packages of PyPI.
<!-- /figures -->

- **Garbage collection**: garbage in cycles takes a bounded place: a collection comes when the process has twice what it had after the last one, and 256 MB, or a quarter more when it is already bigger than that and coming early costs little, if not before. Until 24 December a loop of cyclic objects took 2.4 GB, and was no longer collected. A collection costs what changed since the last one, more or less: 4.4 million instructions in a small program, 12.5 million with 60,000 objects that stay as they are.
- **Several interpreters**: 12 threads that make 36 interpreters one after the other, each importing ten modules, while the main thread collects without a pause, take 4 to 9 times CPython's processor time, according to the load of the machine.

An earlier version of this page claimed a 6x advantage over CPython. That compared very short scripts, where CPython's time was mostly the import of `pydantic`.

## Design

- **From source to execution**: the source is parsed to a syntax tree, resolved and compiled to an intermediate form (`VM/Code.lean`, `VM/Compile.lean`), which `VM/Eval.lean` walks. CPython's bytecode is generated only when something asks for it: `dis`, `marshal`, a debugger.
- **Generators and coroutines** are explicit continuations, so they need no threads.
- **Objects**: Python objects are Lean values; mutable ones live behind reference cells (`Cell`, in `VM/Value.lean`) that allow in-place updates. Integers are Lean's arbitrary-precision `Int`.
- **Memory** is reference counted, with a collector for cycles. Cells reached from `sys`, `builtins` and the modules of each interpreter are remembered, with a mark set at each write: a collection looks again only at what changed, then remembers the new objects that it found alive.
- **C API**: a Lean value that goes to C gets a block with CPython's memory layout (a "mirror"); objects of types written in C are the blocks themselves. Lists and dicts are brought up to date at each crossing, if they changed. `LeanPython/VM/Capi/README.md` describes this in detail.
- **System libraries** (OpenSSL, SQLite, libffi, ncurses…) are found by name at run time, so that the program starts without them.
- Set `LEANPYTHON_LIB=$PWD/PythonLib/src:$PWD/PythonLib/cpython` to try changes to the Python library without rebuilding.

## Testing

```bash
lake test                    # Lean unit tests (#eval/#guard assertions)
./test_conformance.sh        # programs whose output must equal the one recorded from CPython 3.12
./test_cpython.sh test_dict  # CPython's own tests, all of them without a name
tests/replacements.sh        # our replacements of third-party packages, compared with the real ones
tests/capi/run.sh python3.12 # extension modules in C, compared with the CPython given
python3 tests/locales.py .lake/build/bin/leanPython python3.12   # what `setlocale` changes, on 21 locales; needs localedef
tests/libraries.sh           # programs on a system without OpenSSL, SQLite, libffi, Tk…, which it hides
tests/packages/pip.sh        # a new environment, ten packages from PyPI and a program for each
tests/packages.sh            # pip, build tools, packages compiled from source; needs PyPI
./test_leanspec.sh           # E2E integration tests (19 tiers against real leanSpec files)
./test_leanspec_imports.sh   # leanSpec module import coverage (PASS/XFAIL/FAIL)
```

leanSpec's own test suite (106 files) gave the same results as CPython at its last full run: 2792 tests pass, and the 29 that need the native `lean_multisig_py` prover fail in both. `CLAUDE.md` has the command.

With the real module, all 2821 pass (macOS on ARM64, 25 December 2026; not tried on Linux). Its repository holds binaries for CPython 3.12 on macOS (ARM64) and Linux (x86-64), so there is nothing to compile; take the commit that leanSpec's `uv.lock` names:

```bash
git clone https://github.com/anshalshukla/leanMultisig-py
git -C leanMultisig-py checkout 13703c11e6e8d98be29e1b0cbe6f2d5a8df51d55
export PYTHONPATH=$PWD/leanMultisig-py     # before the command of CLAUDE.md
```

When a test and CPython disagree, the test is wrong: CPython 3.12 is the reference for everything.

## Project structure

```
LeanPython/
  VM/              -- Tokenizer, parser, compiler to a small IR, evaluator, object model, garbage collector
  VM/Lib/          -- The modules CPython writes in C
  VM/Bytecode/     -- CPython's bytecode: generation, execution when traced, code objects
  VM/Capi/         -- The C API, for extension modules and programs that embed the interpreter
  Interpreter/     -- Entry points
  Lexer/, Parser/, AST/ -- First lexer and parser, kept for their tests
  Runtime/, Stdlib/     -- First engine, no longer used, kept on purpose
PythonLib/cpython/ -- The pure Python part of CPython's library, embedded in the binary at build time
PythonLib/src/     -- Replacements of third-party packages, and helpers, in Python
PythonLib/src/_dev/ -- Headers and build variables for extension modules
Main.lean          -- CLI entry point
LibPython.lean     -- Entry point of libpython3.12
LeanPythonTest/    -- Lean test suite (lexer, parser, interpreter, stdlib)
tests/conformance/ -- Python programs with the output of CPython 3.12
tests/cpython/     -- Runner for CPython's test suite, and the reasons of the failures that we expect
tests/final/       -- The whole of CPython's suite, compared with CPython
tests/speed/       -- 64 programs measured against CPython
tests/capi/        -- Extension modules in C, compared with CPython
tests/packages/, tests/packages.sh -- pip, build tools and real packages
tests/embed/, tests/embed.sh       -- Programs in C that embed the interpreter
tools/             -- Generators of tables, headers and libpython3.12
docs/              -- One page per part: how it holds together, its rules, what remains
HANDOFF.md, PASSATION.md, JOURNAL.md -- State of the project, what is next, and its history
```

See `CLAUDE.md` for the full file listing. `PLAN.md` is the first development plan, kept for its analysis of leanSpec and its history; the current plan is [above](#what-remains-to-be-done).

## Contributing

The codebase is still rapidly changing. Big PRs might not be able to catch up with the whole pace.
