# Handover

*24 December 2026.* For whoever goes on with leanPython: where it stands, how to work on it, what comes next. [PASSATION.md](PASSATION.md) is a short version in French. What the interpreter does, and what it does not, is in the [README](README.md); this page does not repeat it.

## Where it stands

- **Branch** `claude/epic-bohr-mbysyk`. **The code is frozen since commit `ed43d48`**: only corrections of regressions come in until the final check is over. The commits after it change the documentation and the tools of the tests.
- **A first freeze**, `acc1534`, was measured in the morning: 669 parts of 669, 99.39 % of CPython's 42,871 tests gave CPython's result. Odoo, run after it, showed faults that no other test had shown, so the code was opened again: corrections, less memory, a second lot of speed (`docs/odoo.md`, `docs/speed.md`, [JOURNAL.md](JOURNAL.md)).
- **The final check of `ed43d48`** is made by three sessions, each on a machine of its own: CPython's suite (`tests/final`), packages (`tests/packages`), Odoo (`tests/odoo`). Each starts from a clone with `tests/build.sh` and pushes its results to its own branch: `claude/mesure-suite`, `claude/mesure-paquets`, `claude/mesure-odoo`. The figures will replace those of the README, which come from earlier versions.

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
| [docs/odoo.md](docs/odoo.md) | Odoo 20 on the interpreter: what was compared, known differences, what it asks of an interpreter |
| [docs/next-speed.md](docs/next-speed.md) | speed and memory: the next thirteen subjects, in order, with their measures |
| [docs/next-language.md](docs/next-language.md) | the differences from CPython that remain, each with a program, in order |
| [tests/final/README.md](tests/final/README.md), [tests/packages/README.md](tests/packages/README.md), [tests/odoo/README.md](tests/odoo/README.md) | how to make the final check again, from a fresh machine |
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
| **`numba`** crashes at the second call of a compiled function | a correction is written; it worked on a trial build, it has to be built and checked again on `ed43d48` | [docs/c-api.md](docs/c-api.md#numba-0681), branch `stay` |
| **Watchers of dicts, functions and code objects** | a draft that was never compiled as a whole | [docs/language.md](docs/language.md), branch `watchers` |
| **`pyvenv.cfg`** beside a program that embeds the interpreter | not begun | [docs/c-api.md](docs/c-api.md) |
| **Faults found by the final check of packages** | five, each with a small program | [differences.md](tests/packages/results/differences.md), [docs/packages.md](docs/packages.md) |

**Three branches of work in progress are on GitHub**: `stay`, `watchers` and `wt/vitesse-gen`. What the last one held has landed since, in another form. They have "wip" commits, not checked enough to be merged: each page says what must be built and tested first. `watchers` starts from an older version (`ce19d40`); only its last commit, `1854977`, is the draft of the watchers.

### Without an end

Speed, and the remaining differences from CPython. They go on after the closing, version after version, each in a lasting session of its own: [docs/next-speed.md](docs/next-speed.md) and [docs/next-language.md](docs/next-language.md) are their lists.

## Expected failures

- **CPython's suite**: [`tests/cpython/known.txt`](tests/cpython/known.txt), one reason for each. Three are faults still to be corrected (`todo`: two tests of `test_ast`, one of `test_frame`); the others are limits described in the README, or come from the way the suite is run.
- **`test_embed`**: 10 of 71, in the README under [The 10 tests of `test_embed` that fail](README.md#the-10-tests-of-test_embed-that-fail).
- **leanSpec**: 29 tests that need the native prover `lean_multisig_py`; they fail with CPython too.
- **Suites of packages**: README, [Packages with native code](README.md#packages-with-native-code).
