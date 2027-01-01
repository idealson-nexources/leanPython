# LeanPython

Python 3.12 interpreter in Lean4, targeting the leanSpec Ethereum consensus spec.

## Build Commands

- `lake build` — build the LeanPython library and executable
- `lake test` — run tests (builds LeanPythonTest driver; `#guard` failures = build errors); it reads the files of `references/leanSpec`
- `lake build` builds none of the theorems (`VM/Kernel*.lean`): before proofs of another repository are run against this one, build them by name or run `lake test`, else they may read the `.olean` of an earlier revision; `lake build --no-build` with their names fails if one is not up to date
- `lake exe leanPython` — run the interpreter
- `./test_conformance.sh [name ...]` — compare `tests/conformance/*.py` with output recorded from CPython 3.12
- `./test_cpython.sh [name ...]` — run CPython 3.12.16's own tests, e.g. `./test_cpython.sh test_dict`
- `tests/capi/run.sh` — extension modules written for our tests, compiled with CPython's headers, against CPython's output
- `python3 tests/reads.py`, `tests/writes.py`, `tests/cells.py`, `tests/turns.py` — checks of the source: reads made too early, writes that the collector would not hear of, global cells and whose they are (interpreter, thread, all), who may give the turn (the GIL)
- `python3 tests/hypotheses.py` — the table of `docs/kernel.md` that says of each hypothesis of the theorems what kind it is, against the sources
- `python3 tools/native_len.py --check`, `python3 tests/native/len.py`, `tests/native/refused.py` — the C of `len` for a list: is it still what `VM/KernelLenCode.lean` says; compiled, does it give what the evaluator gives; what C the tool refuses (`docs/native-length.md`)
- `python3 tests/texts.py` — places that look at a text and forget one of its two forms (`docs/texts.md`)
- `python3 tests/random_texts/compare.py CPYTHON LEANPYTHON [first last]` — random calls with surrogates and private characters, against CPython
- `leanPython tests/checksum_memory.py` — the program of `docs/text-loop.md` where the memory is short, around the sizes where the interpreter asks for room
- `python3 tests/early.py` — what C may call before Lean has started, in a program that embeds, touches no value of Lean (after `lake build libpython`)
- `python3 tests/mutants.py COPY [name ...]` — makes the C behind texts wrong, one way at a time, in a built copy: `LeanPythonTest/Texts.lean` must fail each time (`cellGet`: the read of a cell, and `Reads.lean`; `cellRead`, `cellTake`, `listSet`: lists, and `Owed.lean`); slow
- `LEANPYTHON_GCCHECK=1` — every collection is compared with a full search; for the tests, slow
- `LEANPYTHON_GCSTATS=1` — each search of the collector says how many cells it went through, how many it left aside, and how many of these it read again
- `python3 tests/arguments/compare.py CPYTHON LEANPYTHON [word ...]` — wrong arguments given to every function and method of the modules in C: which errors differ; `signatures.py` beside it: texts and signatures
- `python3 tests/documentation.py CPYTHON LEANPYTHON DOC [page ...]` — the examples of CPython's documentation, run by both
- `tests/packages.sh [name ...]` — pip, setuptools, build backends and native packages, from PyPI
- `tests/packages/pip.sh [package ...]` — only a new venv, `pip install` of the ten native packages from PyPI (wheels) and a program for each; `EXE=` chooses the interpreter
- `tests/replacements.sh [-v] [name ...]` — compare the replacements of third-party packages with output recorded from the real ones (`-v` shows what they refuse)
- `./test_leanspec.sh`, `./test_leanspec_imports.sh` — run and import real leanSpec files
- `tools/libpython.py`, then `tests/embed.sh CONFIG [static]` — build and check `libpython3.12` (programs in C that embed the interpreter)
- leanSpec's own tests: from `references/leanSpec`,
  `leanPython -c "import sys, pytest; sys.path[1:1] = ['src', 'packages/testing/src']; sys.exit(pytest.main(['-q', 'tests/lean_spec/types']))"`
  (with `LEAN_ENV=test LEANPYTHON_REPLACEMENTS=1` in the environment; 29 tests need the native `lean_multisig_py` on `PYTHONPATH`: README, Testing)
- `LEANPYTHON_REPLACEMENTS=1` — let programs import the replacements of third-party packages (`PythonLib/src`), which are hidden otherwise
- On macOS: [docs/macos.md](docs/macos.md); the reference is Homebrew's `python3.12`, and `NAME.darwin.out` is the expected output of a program of `tests/conformance` that differs there
- `export LEANPYTHON_LIB=$PWD/PythonLib/src:$PWD/PythonLib/cpython` — use the Python library from disk, to test edits there without rebuilding
- Compiled code is kept in `~/.cache/leanpython` (`LEANPYTHON_CACHE=<dir>` moves it, `LEANPYTHON_CACHE=` turns it off; `-B` writes nothing)
- `python3 tests/speed/profile/make.py` — makes again the profile that clang reads (`tools/profile/`, Linux x86-64), before each version; `LEANPYTHON_PROFILE= lake build` builds without it; `make.py --check`: do the functions find their counts?
- `LAKE_ARTIFACT_CACHE=true LAKE_CACHE_DIR=<dir> lake build` — share build results between several worktrees

## Project Structure

```
LeanPython/
  VM/                — the interpreter
    Value.lean       — Value, Cell (mutable reference), Dict, PSet, ClassData, guards for finalizers, M := EIO Value
    Points.lean      — how a text with surrogates is a `String`: `Value.str`, `Value.wide` (`docs/texts.md`)
    Tokens.lean, Syntax.lean, Parse.lean — tokenizer, syntax tree (`Syn`), hand-written parser for valid programs
    Grammar.lean, python.gram — CPython's grammar, run only to find the message of a syntax error
    Symtab.lean      — symbol tables (port of symtable.c); Unparse.lean — ast_unparse.c
    Code.lean        — intermediate representation (IR); Compile.lean — tree → IR
    Tree.lean        — compiled code as bytes, and the cache directory that keeps it
    Release.lean     — the end of a value, in the order of CPython
    Obj.lean         — interpreter state, built-in classes, exceptions, attribute access, calls, class creation, weak references
    Gc.lean, Order.lean — cyclic garbage collector; the order of the finalizers that it runs
    Ops.lean         — operators, protocols (iteration, hashing, comparison), repr/str
    Recur.lean       — recursion in `M` that the kernel can follow: the order for `partial_fixpoint`, `M.view`; Kernel.lean, KernelExc.lean, KernelInt.lean, KernelText.lean, KernelLoop.lean, KernelFinally.lean, KernelCalls.lean, KernelResume.lean, KernelDict.lean, KernelAttr.lean, KernelModel.lean, KernelMixed.lean, KernelMixedModel.lean, KernelInit.lean, KernelNew.lean, KernelNewModel.lean, KernelRows.lean, KernelRuntime.lean, KernelGround.lean, KernelHost.lean, KernelListSet.lean, KernelRanged.lean, KernelPop.lean, KernelMethod.lean, KernelStrip.lean, KernelDivide.lean, KernelIter.lean, KernelModule.lean, KernelDefaults.lean, KernelWalkModel.lean, KernelDisplay.lean, KernelLists.lean, KernelMutate.lean, KernelSlice.lean, KernelRemove.lean, KernelChain.lean, KernelBind.lean, KernelDef.lean, KernelFill.lean, KernelC.lean, KernelLenCode.lean (written by `tools/native_len.py`: do not edit), KernelLen.lean, KernelLenCall.lean, KernelMemory.lean, KernelWithLists.lean, KernelClient.lean, KernelClientModel.lean, KernelClientSeen.lean, KernelClientRun.lean, KernelClientRunModel.lean, KernelAsked.lean, KernelAskedRun.lean, KernelAskedModel.lean, KernelTextLoop.lean, KernelTextLoopModel.lean, KernelTextRoom.lean, KernelTextEnum.lean, KernelTextCall.lean, KernelTextCallModel.lean, KernelTextTree.lean — theorems about the evaluator that runs (`docs/kernel.md`)
    Resume.lean      — how a program in Lean hands a call to the interpreter and goes on (`docs/resume.md`)
    Eval.lean        — expressions, statements, function calls, generators, imports; its functions end with `partial_fixpoint`, not `partial`: they have equations
    Bytecode/        — CPython's bytecode: made from the IR for `dis`, and run (`Run.lean`) for code that is traced, monitored or shown with its specialized forms
    Monitor.lean     — `sys.monitoring`
    Capi/            — the C API for extension modules; read `Capi/README.md` before changing it
    Builtins.lean    — built-in functions, exec/eval/compile, traceback text
    Types.lean, Objects.lean, Excs.lean, Numbers.lean, Containers.lean, Strings.lean, Text.lean — the built-in types
    Buffer.lean, Memview.lean — buffers and memoryview
    NumFmt.lean, Dec.lean — number ↔ text, decimal arithmetic
    Codec.lean, Unicode.lean, cjk.txt, unicode.txt — text encodings, character database
    Hash.lean, Zlib.lean, Bz2.lean, Lzma.lean — hashes and compression
    Mod.lean         — helpers for writing a module in Lean (`defMod`, `fnS`, `regS`, `mkCls`, `mkStructSeq`…)
    Ffi.lean         — functions of system libraries, found by name at run time (dlopen); `withTurn`: the one way in for C code that calls Python back
    Vfs.lean         — the embedded library seen as files; Fast.lean — searches in text done in C; Ref.lean — what these mean, said with lists
    interp_cells.txt — global cells that all interpreters share, and why (checked by `tests/cells.py`)
    Lib/*.lean       — the modules CPython writes in C, one or a few per file; the first line of each file names them
    Lib.lean         — imports them all, registers the embedded library
    Regex.lean, NdArray.lean, Native.lean — helpers behind the replacements of third-party packages
    docs.txt, ast_nodes.txt, stdlib_names.txt, usage.txt, ssl_errors.txt — tables included in the binary
  Interpreter.lean, Interpreter/Core.lean — entry points: interpret (from Lean), runProgram (from the CLI)
  Interpreter/Places.lean — where a program that embeds finds its library (`getpath.py`); Interpreter/Cli.lean — options and environment; Interpreter/Embed.lean — `Py_Initialize`, `PyConfig`… (from C)
  Lexer/, Parser/, AST/ — first lexer and parser, kept for their tests; the VM only uses `AST/Types`
  Interpreter/{Eval,Types}.lean, Runtime/, Stdlib/ — former engine, no longer imported by anything (kept on purpose; `Eval.lean` does not compile since `604b0f43`, 21 December 2026, which changed `AST/Types.lean`: not to be repaired)
PythonLib.lean, PythonLib/Embed.lean — embed the Python library at build time (`Start.lean`: keeps the Lean compiler out of the executable)
PythonLib/cpython/   — the pure Python part of CPython 3.12.16's `Lib`, unmodified: do not edit
PythonLib/src/       — searched first: replacements of third-party packages, helpers (`_excprint`, `_repl`, `_embedded`)
PythonLib/src/_dev/  — headers and build variables for extension modules, made by `tools/dev_files.py` (`--darwin` for macOS): do not edit `files/`
tools/               — generators of the tables (`docs.py`, `unicode_tables.py`, `cjk_tables.py`) and of `_dev` (`dev_files.py`); `profile/` — what clang is told of the program (`docs/next-speed.md`, 14)
Main.lean            — CLI entry point; LibPython.lean — entry point of `libpython3.12.so`
LeanPythonTest/      — `lake test`: lexer, parser, interpreter, modules, library
tests/conformance/   — Python programs (.py) with CPython 3.12's output (.out)
tests/capi/, tests/embed/, tests/packages/ — extension modules, programs that embed the interpreter, packages of PyPI with native code
tests/replacements/   — programs for the replacements in `PythonLib/src`, with the output of CPython 3.12 and the real package
tests/cpython/run.py — runs one file of CPython's test suite (used by `test_cpython.sh`)
tests/cpython/known.txt — why tests of CPython's suite fail here: one reason per line; a failure without a line is a regression
tests/final/         — the whole suite of CPython, compared with CPython's results (its README says how)
tests/speed/         — 64 programs, in instructions and time, against CPython
docs/                — one page per part of the interpreter: how it holds together, rules, what remains
HANDOFF.md, PASSATION.md (in French), JOURNAL.md — state of the project, what is next, what was done and why
```

## Conventions

- CPython 3.12 is the reference: when a test and CPython disagree, fix the test. Record a new `.out` by running the `.py` with CPython 3.12.
- What depends on the system or the processor says so with `Ffi.isMac`, `Ffi.plat linux mac` or `%:ifdef __APPLE__`; the numbers of each system are its own, never imitated.
- What CPython writes in C is written in Lean (`VM/Lib`), after the C source; what it writes in Python is taken unmodified (`PythonLib/cpython`).
- A feature that is not supported must raise (`NotImplementedError`, `NotSupportedError`…), never return an invented result.
- After changing `docs.txt` or another included table, delete the compiled module that includes it: Lake does not see the change.
- A global cell is shared by all interpreters (`interp_cells.txt` says why), or each has its own (`Lib/Interps.lean`), or each thread in each interpreter (`TState`, `Lib/Thread.lean`).
- What a thread touches without holding the turn (the GIL), with a lock or an `IO.Ref`, must be made new in the child of a fork (`afterForkChild`, `Lib/Posix.lean`).
- A definition whose code is replaced (`@[extern]`, `@[implemented_by]`) and whose logical body does not say what runs must be `opaque` (`LeanPythonTest/Logic.lean` refuses others).
- A text is `.str s` or `.wide s`: match both (or `v.text?`), make it with `mkText`, `.lit "…"` for a literal, or `.str s (h := proof)`; count with `lenP` and `points` (`docs/texts.md`).
- `a && (← f x)` runs `f` even when `a` is false: write `if a then f x else pure false` when `f` reads memory, makes a reference or runs Python code (`tests/reads.py`).
- A function in C (`@[extern]`) that counts references, tells the address of a value, or reads a cell, a guard or memory is an action (`BaseIO`); `LeanPythonTest/PureC.lean` is the closed list of those that are none.
- What the end of an object, the allocator or a signal writes is a `Late` (`mkLate`), not a `Cell` (`LeanPythonTest/Reads.lean`).
- Mutable state in `VM/` uses `Cell`/`mkCell`, not `IO.Ref`: values reachable from an `initialize`d `IO.Ref` are marked multi-threaded and get copied on every update.

## Code Style

- `set_option autoImplicit false` at the top of every file
- No trailing whitespace
- Follow existing patterns in the codebase
- Do NOT use `/-! ... -/` module doc comments inside `mutual` blocks (they are commands, not comments; use `-- ...` instead)
- Use `partial def` for all recursive parser/interpreter functions, but for the evaluator (`VM/Eval.lean`): `partial_fixpoint` there, with the rules at the end of `docs/kernel.md`
- Structures cannot be in `mutual` blocks; use `inductive Foo where | mk : ...` instead
- `Std.HashMap` and `Std.HashSet` require `import Std.Data.HashMap` / `import Std.Data.HashSet`; use `{}` for empty (not `.empty`)
- Lean 4.37: `String.drop` returns `String.Slice`; use `String.ofList (s.toList.drop n)` for `String` result
- Lean 4.37: `Array.eraseIdx` requires bounds proof; use `(arr.toList.take i ++ arr.toList.drop (i+1)).toArray` instead

## State and plan

`HANDOFF.md` says where the project stands and what comes next; read the page of `docs/` for the part that you touch. `PLAN.md` is the plan of the first engine.
