# leanPython

**Warning: This codebase was vibe-coded with Claude. Do not use this for anything of value.**

No theorem proving is involved yet. This is plain Lean4 code that happens to be written in a language with a proof assistant -- we're not using that capability at this stage.

LeanPython is a Python 3.12 interpreter written in Lean4. The end goal is to interpret the [leanSpec](https://github.com/leanEthereum/leanSpec) Ethereum consensus specification, making Python specs usable from within Lean4. It runs leanSpec's own test suite (106 files) with the same results as CPython: 2792 tests pass, and the 29 that need the native `lean_multisig_py` prover fail in both.

## Features

**Language**: all of Python 3.12's syntax, including generators and coroutines, `match`, decorators, `async`/`await`, exception groups (`except*`), type parameters (`def f[T]`, `type X = ...`), metaclasses and descriptors, `exec`/`eval`, tracebacks, and an interactive session.

**Standard library**: the pure Python modules of CPython 3.12.16, unmodified, over modules written in Lean for what CPython writes in C (`_io`, `_datetime`, `_decimal`, `_pickle`, `_sre`, `_socket`, `zlib`, …). `ssl`, `sqlite3`, `ctypes`, `curses`, `readline`, `dbm` and `uuid` use the system's libraries, loaded at run time as CPython does; without the library the module is absent.

**Third-party packages**, rewritten to the extent leanSpec needs them: `pydantic`, `numpy`, `pytest`, `hypothesis`, `yaml`, `httpx`, `aiohttp`, `cryptography`, `prometheus_client`. A real one that is installed goes before its replacement.

**Packaging**: virtual environments, `pip`, `setuptools`, `wheel`, `build` and the usual build backends work with pure Python packages; a few packages with native code work too, see [Installing packages](#installing-packages).

### Known limitations

- Programs run on an evaluator over a tree. `co_code`, `dis` and `marshal` give CPython's bytecode, and code that is traced or monitored runs it; it is never specialized, so `dis.dis(f, adaptive=True)` shows no specialized instruction.
- Threads are system threads, but one at a time runs Python code, as under CPython's GIL.
- Extension modules compiled for CPython 3.12 (`.so`) are loaded through a C API written in Lean, which is being completed: a function that is still missing makes the import fail with `undefined symbol`. See `LeanPython/VM/Capi/README.md`.
- One interpreter per process: `_xxsubinterpreters` and `_xxinterpchannels` do not exist, as on a CPython built without them. Neither do CPython's own test modules (`_testcapi`, `_testinternalcapi` in part, `_xxtestfuzz`), nor `nis`, which needs `libnsl`.
- `tracemalloc.start()` raises `NotImplementedError`: Lean's runtime has no hook on its allocator, and values share or reuse memory in ways that would make sizes and tracebacks wrong. The other functions of the module answer as when tracing is off.
- A function that is already running when tracing or monitoring begins gets no `INSTRUCTION` or `opcode` events, unless its code itself names `settrace`, `set_trace`, `set_events` or `breakpoint`.
- Modules of the library are never frozen: `-X frozen_modules` changes nothing. C code cannot replace the evaluation of frames (PEP 523).
- For C code, `ma_version_tag` of a dict is always 0 and watchers of dicts, functions and code objects raise `NotImplementedError` (a change of a dict is seen when C runs next, not at once, and a function or a code object that ends has no block of its own left to give to C); those of types work. `tp_del`, the finalizer from before PEP 442, is not called for a class that a `class` statement made, nor do its instances leave the garbage collector when C clears the flag of the class: C sees a copy of such classes. Memory comes from `malloc`: `PYTHONMALLOC=pymalloc` changes nothing, the `debug` values add CPython's checks.
- Small integers and strings compare by value with `is`.
- Lean's characters exclude surrogates: `chr(0xD800)` to `chr(0xDFFF)` are kept as the private characters `chr(0xF1800)` to `chr(0xF1FFF)`, which programs therefore cannot use for themselves.
- Looking up an attribute never calls the `__eq__` of a key of `__dict__` that is not a string: names are looked up without running Python code.
- Bound methods have no identity of their own: a weak reference to one is dead at once, even while a variable holds the method.
- The cyclic garbage collector has no generations: every collection looks at everything. `gc.get_objects(generation=n)` finds nothing in the young ones, collections start less often than the thresholds say when there is much to look at, and the number that `gc.collect()` returns counts what the interpreter allocated, which is not always the number of objects CPython would count (functions, tuples).
- `gc.DEBUG_SAVEALL` raises `NotImplementedError`: what the collector finds is memory, from which an object cannot be made again.
- The Lean runtime starts threads of its own and opens descriptors (3 to about 10) before the program: files opened by a program get higher numbers than under CPython, and a program that lists its descriptors sees them.
- Python code does not run on the first thread of the process: `os.unshare` and `os.setns` act on the calling thread, so `/proc/self/ns` (which is about the first one) does not show their effect; `/proc/thread-self/ns` does.
- `lean_multisig_py` (native XMSS aggregation) is absent: the leanSpec tests that need it fail, as they do under CPython without that package.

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

The first build downloads the Lean toolchain and compiles everything -- this takes a few minutes.

Write a Python file and run it:

```bash
echo 'print("Hello, World!")' > hello.py
lake exe leanPython hello.py
```

The binary takes the usual options: `leanPython [-c command | -m module | file | -] [arg ...]`, and opens an interactive session without arguments. `-m pytest` and `-m unittest` run test files.

Run the tests:

```bash
lake test                    # Lean unit tests (#eval/#guard assertions)
./test_conformance.sh        # programs whose output must equal the one recorded from CPython 3.12
./test_cpython.sh test_dict  # CPython's own tests, all of them without a name
./test_leanspec.sh           # E2E integration tests (19 tiers against real leanSpec files)
./test_leanspec_imports.sh   # leanSpec module import coverage (PASS/XFAIL/FAIL)
```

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

Programs written in C can embed the interpreter (`Py_Initialize`, `PyConfig`, `PyRun_SimpleString`, `Py_RunMain`, `Py_FinalizeEx`…). The libraries for that are a separate target, since most users do not need them:

```bash
tools/libpython.py                                    # after lake build; needs binutils
lake exe leanPython -m _dev install /opt/leanpython   # now also lib/libpython3.12.so, python3-embed.pc
gcc $(/opt/leanpython/bin/python3.12-config --cflags --ldflags --embed) host.c -Wl,--allow-shlib-undefined -Wl,-rpath,/opt/leanpython/lib
tests/embed.sh /opt/leanpython/bin/python3.12-config  # check
```

- `libpython3.12.so` (46 MB) loads Lean's own shared library, `libleanshared.so` (246 MB), installed next to it: Lean's static runtime is compiled for programs only.
- `libpython3.12.a` (in `python3.12-config --configdir`) needs nothing but the C library. Link with `-Wl,--gc-sections`, which leaves the Lean compiler out (programs of 60 MB), and with `'-Wl,--export-dynamic-symbol=Py*' '-Wl,--export-dynamic-symbol=_Py*'`: extension modules look for the C API in the program.
- Not supported: sub-interpreters, starting in two parts (`_init_main = 0`), choosing the hash seed in `PyConfig` (set `PYTHONHASHSEED`).

`sysconfig` describes CPython's build on x86-64 Linux, so its `MODULE_*` variables are about modules that are written in Lean here.

Packages with native code, each checked with the program of its name in `tests/packages/`, from PyPI's wheel and compiled from source:

| Package | Wheel | From source | Its own tests |
| --- | --- | --- | --- |
| markupsafe | works | works | all pass |
| python-ldap | no wheel on PyPI | works | all pass |
| Pillow | works | works | 5004 pass, 1 fails |
| cffi | works | works | all pass but 1 and 3 that take too long |
| greenlet | works | works | most pass; one runs out of memory |
| gevent | works | works | 86 files of 131 pass |
| lxml | works | works | all pass, `test_xmlpullparser` takes too long |
| cryptography | works | works | 4626 pass, as with CPython |
| psycopg2 | works | works | 748 of 749 pass, as with CPython |
| numpy | works | works | being checked |

Calls between Python and C are slow: `a + a` with two small numpy arrays takes 100 times as long as with CPython.

The C API is recent: programs that do more than these checks may still find a function that is missing or wrong.

`tests/packages.sh` checks all this, and compiles the packages listed in `tests/packages/matrix.txt` (it needs PyPI; on Debian, `libpq-dev libxml2-dev libxslt1-dev libjpeg-dev zlib1g-dev libldap2-dev libsasl2-dev libev-dev`, and Rust for `cryptography`).

## Project structure

```
LeanPython/
  VM/              -- Tokenizer, parser, compiler to a small IR, evaluator, object model
  VM/Lib/          -- The modules CPython writes in C
  Interpreter/     -- Entry points
  Lexer/, Parser/, AST/ -- First lexer and parser, kept for their tests
PythonLib/cpython/ -- The pure Python part of CPython's library, embedded in the binary at build time
PythonLib/src/     -- Replacements of third-party packages, in Python
Main.lean          -- CLI entry point
LeanPythonTest/    -- Lean test suite (lexer, parser, interpreter, stdlib)
tests/conformance/ -- Python programs with the output of CPython 3.12
tests/cpython/     -- Runner for CPython's test suite
tests/packages.sh  -- pip, build tools and real packages
```

See `CLAUDE.md` for the full file listing and `PLAN.md` for the development plan.

## Performance

LeanPython is slower than CPython 3.12: about 6 to 14 times on tight loops over integers, attributes, calls and containers, and much more on code that leans on C or JIT-compiled packages (leanSpec's `xmss/test_interface.py` takes 90 s against 1.4 s, `test_hypercube.py` 60 s against 5 s). It starts in about 35 ms. Hash functions, regular expressions, compression and the element-wise operations of `numpy` are written in Lean.

An earlier version of this page claimed a 6x advantage over CPython. That compared very short scripts, where CPython's time was mostly the import of `pydantic`.

## Design

- Source is parsed to an AST, resolved and compiled to an intermediate form (`VM/Code.lean`, `VM/Compile.lean`), which `VM/Eval.lean` walks. Generators and coroutines are explicit continuations, so they need no threads.
- Python objects are Lean values; mutable ones live behind reference cells (`Cell`, in `VM/Value.lean`) that allow in-place updates.
- Integers are Lean's arbitrary-precision `Int`.
- Memory is reference counted, with a collector for cycles.
- Set `LEANPYTHON_LIB=$PWD/PythonLib/src:$PWD/PythonLib/cpython` to try changes to the Python library without rebuilding.

## Contributing

The codebase is still rapidly changing. Big PRs might not be able to catch up with the whole pace.
