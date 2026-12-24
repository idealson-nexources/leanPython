# Handover

*24 December 2026.* For whoever goes on with leanPython: where it stands, how to work on it, what comes next. [PASSATION.md](PASSATION.md) is a short version in French. What the interpreter does, and what it does not, is in the [README](README.md); this page does not repeat it.

## Where it stands

- **Branch** `claude/epic-bohr-mbysyk`. **The code is frozen since commit `acc1534`**: only corrections of regressions come in until the final check is over. The commits after it change the documentation and the tools of the tests.
- **The final check is running** on `acc1534`: all of CPython 3.12.16's suite, packages, leanSpec, speed. Its figures will replace those of the README, which come from earlier versions.
- **Rehearsal of that check**, on `9c7bb0a`: 99.10 % of CPython's 42,871 tests gave CPython's result, without a crash. Everything that it found has been corrected since, or has its reason in [`tests/cpython/known.txt`](tests/cpython/known.txt).

## Start here

1. `lake build` (the first time takes long), `lake test`, `./test_conformance.sh`. The commands are in [CLAUDE.md](CLAUDE.md) and in the README, "Testing".
2. Read `CLAUDE.md`: the structure of the source and the rules of the code.
3. Then the page of the part that you touch. Each says how the part holds together, which rules cost us time to learn, what is not done and where to begin:

| Page | Subject |
| --- | --- |
| [docs/language.md](docs/language.md) | tokenizer, compiler, evaluator, bytecode, `.pyc` files, tracing, `tracemalloc` |
| [docs/runtime.md](docs/runtime.md) | garbage collector, finalizers, threads, fork, signals, locales, sockets |
| [docs/c-api.md](docs/c-api.md) | C API, embedding, several interpreters, `numba` |
| [docs/packages.md](docs/packages.md) | `pip`, packages with native code, suites of packages |
| [docs/speed.md](docs/speed.md) | how speed is measured, fast paths, what remains; replacements of packages, leanSpec |
| [tests/final/README.md](tests/final/README.md) | how to make the final check again |
| [JOURNAL.md](JOURNAL.md) | what was done, day by day, and why |

`PLAN.md` is the plan of the first engine; it is kept as a record.

## Rules that hold everywhere

- **CPython 3.12.16 is the reference.** When a test and CPython disagree, the test is wrong. Expected outputs are recorded from CPython, never written by hand.
- **Never an invented result.** What is not supported raises a clear error.
- **What CPython writes in C is written in Lean; what it writes in Python is taken as it is.** `PythonLib/cpython` is never edited.
- **The former engine stays**: `LeanPython/Interpreter/{Eval,Types}.lean`, `Runtime*`, `Stdlib*` are imported by nothing and kept on purpose.
- **A result belongs to the binary that gave it.** After a rebuild, run the checks again: the last lot had two faults that only this showed.
- **A crash that comes "sometimes" may be a fault of every run.** `tests/freed.py` builds an interpreter that refuses each use of a freed object; use it before you run a program a hundred times.
- **Look at the values, not at the absence of errors.** `numpy` once loaded, passed its import, and computed wrong numbers.
- **Before a landing**: build, `lake test`, conformance (also with `LEANPYTHON_GCCHECK=1` if the collector or the evaluator changed), `tests/capi/run.sh`, `tests/replacements.sh`, the programs of the ten packages, `tests/{cells,reads,writes}.py`. Speed is compared in instructions.

## What is left to do

### To close the project

1. The final check, with a reason for each difference.
2. Corrections of the regressions that it finds, and the check again for what they touch.
3. The final figures in the README, `CLAUDE.md` and `PLAN.md`.

### Right after

| Work | State | Where |
| --- | --- | --- |
| **`numba`** crashes at the second call of a compiled function | a correction is written; it worked on a trial build, it has to be built and checked again on `acc1534` | [docs/c-api.md](docs/c-api.md#numba-0681), branch `stay` |
| **Regular expressions**: a new engine, `find` in 530,000 instructions instead of 3,534,000 (CPython 934,000) | written and tested on a trial build | [docs/speed.md](docs/speed.md), branch `wt/vitesse-gen` |
| **`itertools`, dicts, `lru_cache`, `pickle`, `struct`, `decimal`**: 1.4 to 3.5 times fewer instructions | written, tested in part | same branch |
| **Watchers of dicts, functions and code objects** | a draft that was never compiled as a whole | [docs/language.md](docs/language.md), branch `watchers` |
| **`pyvenv.cfg`** beside a program that embeds the interpreter | not begun | [docs/c-api.md](docs/c-api.md) |
| **The rest of `pandas`' suite**: 174 of 417 files | part of the final check | [docs/packages.md](docs/packages.md) |

**The three branches are on GitHub** (`stay`, `wt/vitesse-gen`, `watchers`), as they were at the freeze: work in progress, with "wip" commits, not checked enough to be merged. Do not merge them as they are: each page says what must be built and tested first. `watchers` starts from an older version (`ce19d40`); only its last commit, `1854977`, is the draft of the watchers.

### Without an end

Speed, and the remaining differences from CPython. They go on after the closing, version after version; the README lists both under "Continuous work".

## Expected failures

- **CPython's suite**: [`tests/cpython/known.txt`](tests/cpython/known.txt), one reason for each. Three are faults still to be corrected (`todo`: two tests of `test_ast`, one of `test_frame`); the others are limits described in the README, or come from the way the suite is run.
- **`test_embed`**: 10 of 71, in the README under [The 10 tests of `test_embed` that fail](README.md#the-10-tests-of-test_embed-that-fail).
- **leanSpec**: 29 tests that need the native prover `lean_multisig_py`; they fail with CPython too.
- **Suites of packages**: README, [Packages with native code](README.md#packages-with-native-code).
