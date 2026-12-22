# leanPython

**Warning: This codebase was vibe-coded with Claude. Do not use this for anything of value.**

No theorem proving is involved yet. This is plain Lean4 code that happens to be written in a language with a proof assistant -- we're not using that capability at this stage.

LeanPython is a Python 3.12 interpreter written in Lean4. The end goal is to interpret the [leanSpec](https://github.com/leanEthereum/leanSpec) Ethereum consensus specification, making Python specs usable from within Lean4. It runs leanSpec's own test suite (106 files) with the same results as CPython: 2792 tests pass, and the 29 that need the native `lean_multisig_py` prover fail in both.

## Features

**Language**: all of Python 3.12's syntax, including generators and coroutines, `match`, decorators, `async`/`await`, exception groups (`except*`), type parameters (`def f[T]`, `type X = ...`), metaclasses and descriptors, `exec`/`eval`, tracebacks, and an interactive session.

**Standard library**: around eighty modules, among them `argparse`, `asyncio`, `collections`, `csv`, `dataclasses`, `datetime`, `decimal`, `difflib`, `enum`, `fractions`, `functools`, `gzip`, `hashlib`, `inspect`, `io`, `ipaddress`, `itertools`, `json`, `logging`, `pathlib`, `pprint`, `random`, `re`, `sqlite3`, `statistics`, `struct`, `subprocess`, `tempfile`, `threading`, `traceback`, `typing`, `unittest`, `urllib.parse`, `uuid`, `zlib`.

**Third-party packages**, rewritten to the extent leanSpec needs them: `pydantic`, `numpy`, `pytest`, `hypothesis`, `yaml`, `httpx`, `aiohttp`, `cryptography`, `prometheus_client`. Installed packages (`site-packages`) are not searched.

### Known limitations

- No sockets: network calls fail, except between an `httpx` client and an `aiohttp` server of the same program. No TLS.
- `threading` runs each thread to completion on `start()`; there is no parallelism, and a wait that would need another thread to make progress raises `RuntimeError`.
- `sqlite3` reads and writes real SQLite files but understands a subset of SQL (single table statements, no joins, no locking); the rest raises `NotSupportedError`.
- `lean_multisig_py` (native XMSS aggregation) is absent: the leanSpec tests that need it fail, as they do under CPython without that package.
- `zlib` streams are processed as a whole, and compressed output differs from the C library's (it decompresses to the same data).
- No C extensions, no `pickle`; tracebacks do not underline the failing expression.
- Memory is reference counted without a cycle collector: cyclic garbage stays allocated.

## Getting started

Install [elan](https://github.com/leanprover/elan) (the Lean version manager):

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
```

Clone and build:

```bash
git clone --recurse-submodules https://github.com/zksecurity/leanPython.git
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
./test_leanspec.sh           # E2E integration tests (19 tiers against real leanSpec files)
./test_leanspec_imports.sh   # leanSpec module import coverage (PASS/XFAIL/FAIL)
```

## Project structure

```
LeanPython/
  Lexer/           -- Tokenizer (Python 3.12 tokens, INDENT/DEDENT)
  AST/             -- Python AST node types (mutual inductives)
  Parser/          -- PEG parser producing AST
  VM/              -- Compiler from AST to a small IR, evaluator, object model, native modules
  Interpreter/     -- Entry points
PythonLib/src/     -- The library written in Python, embedded in the binary at build time
Main.lean          -- CLI entry point
LeanPythonTest/    -- Lean test suite (lexer, parser, interpreter, stdlib)
tests/conformance/ -- Python programs with the output of CPython 3.12
```

See `CLAUDE.md` for the full file listing and `PLAN.md` for the development plan.

## Performance

LeanPython is slower than CPython 3.12: about 6 to 14 times on tight loops over integers, attributes, calls and containers, and much more on code that leans on C or JIT-compiled packages (leanSpec's `xmss/test_interface.py` takes 90 s against 1.4 s, `test_hypercube.py` 60 s against 5 s). It starts in about 35 ms. Hash functions, regular expressions, compression and the element-wise operations of `numpy` are written in Lean.

An earlier version of this page claimed a 6x advantage over CPython. That compared very short scripts, where CPython's time was mostly the import of `pydantic`.

## Design

- Source is parsed to an AST, resolved and compiled to an intermediate form (`VM/Code.lean`, `VM/Compile.lean`), which `VM/Eval.lean` walks. Generators and coroutines are explicit continuations, so they need no threads.
- Python objects are Lean values; mutable ones live behind reference cells (`Cell`, in `VM/Value.lean`) that allow in-place updates.
- Integers are Lean's arbitrary-precision `Int`.
- Whatever does not need speed or system access is written in Python, in `PythonLib/src`. Set `LEANPYTHON_LIB=$PWD/PythonLib/src` to try changes there without rebuilding.

## Contributing

The codebase is still rapidly changing. Big PRs might not be able to catch up with the whole pace.
