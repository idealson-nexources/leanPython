# Handover

*25 December 2026.* For whoever goes on with leanPython: where it stands, how to work on it, what comes next. [PASSATION.md](PASSATION.md) is a short version in French. What the interpreter does, and what it does not, is in the [README](README.md); this page does not repeat it.

## Where it stands

- **Branch** `claude/epic-bohr-mbysyk`. The final check is over; the two lasting sessions, speed and language (`claude/vitesse`, `claude/langage`), work at the owner's word and sleep between their lots; what they checked is joined here, last on 27 December. `e281e6d`, the last one measured whole, has texts with surrogates ([docs/texts.md](docs/texts.md)) and numbers that C code changes after they were made: 17 tests of CPython's suite fail here only, and the check on a Mac found nothing to correct. Odoo's server took more time on it than on `b25a4ef`, about a quarter; a cause is found and corrected (`endOf`, `Release.lean`), what remains is being measured. Since then: the proof that a text has no mark is in its type, and what a block of C held ends in the order of CPython. `ba0a921` and `5c54401` (the same with the port to macOS) are measured; `c9c3b39` too, with three lots more (below) and what their check asked for: collections that went through the whole heap for ever after a `__class__ =` (Odoo's tests, 2.7 times slower), the pace of the collections with many objects of C, the references that `sys.getrefcount` shows for some classes, and three crashes with code in C: a class that C has seen ends (`uvloop`), a capsule made by Lean is freed by C (`gevent`), a container that C has seen is garbage in a cycle through an exception. Pull request 2, from the Mac, came after it (`be05579`): `site` loaded before every program, the address in a `repr`, frames made by `PyFrame_New`. **The final version is `e30da26`**: the same with the last three lots, measured whole on 25 December: 99.49 % of the 42,871 tests as with CPython, no crash, no test without a result; the 133 packages; the suites of `gevent`, `greenlet`, `uvloop` and `msgspec`; 2.8 times CPython's time and 2.30 times its instructions. Its weak point is a program that has nearly used up its memory: 14 of 60 cases end where CPython goes on.
- **A first freeze**, `acc1534`, was measured in the morning: 669 parts of 669, 99.39 % of CPython's 42,871 tests gave CPython's result. Odoo, run after it, showed faults that no other test had shown, so the code was opened again: corrections, less memory, a second lot of speed (`docs/odoo.md`, `docs/speed.md`, [JOURNAL.md](JOURNAL.md)).
- **The second freeze**, `ed43d48`, was measured on 24 December by three sessions, each on a machine of its own: CPython's suite (`tests/final`), packages (`tests/packages`), Odoo (`tests/odoo`). Each starts from a clone with `tests/build.sh` and pushes its results to its own branch: `claude/mesure-suite`, `claude/mesure-paquets`, `claude/mesure-odoo`. 99.41 % of CPython's tests, all 133 packages and 411 of `pandas`' 417 files as with CPython; faults of memory, of threads and of `gevent` that only long programs show.
- **The corrected lot**, `1a99570`, takes these faults away. The same sessions measure it again, with three steps more: programs with threads, servers that answer 100,000 to 300,000 requests, and 200 operations made again and again to see the memory that they keep. CPython's suite is as before but for one file, `test_type_aliases`: a crash that the lot had brought (`tests/final/results/7234f46/report.md`).
- **The last correction**, `b13c388`: that crash, and the collector, which never ran by itself under `greenlet` and `gevent` because each change of stack made its count begin again. Found by CPython's suite and by Odoo's evented server. CPython's suite whole: 667 parts of 669 as `ed43d48`, two better, none worse. What the plain suite did not show, more checks did: see the next point.
- **Two crashes and a mix-up of the data of threads, corrected in `ba0a921`.** An old one: `Gc.searchIn` did not look at what `malloc` answered, so that a collection wrote at address 0 when the process was near its limit of addresses (`RLIMIT_AS`, which Odoo sets); found by Odoo's `website` tests after 31 minutes. And one that `1a99570` had brought: a thread that gives its turn for the last time gives its heap back, and mimalloc kept the address in its `pthread` key and read it when the thread ended. It showed about once in fifty runs of `test_multiprocessing_fork.test_manager`: a suite that passes once does not show what is rare, hence the repeated runs of the tests with threads and processes from now on. They showed at once a third fault: `threading.local` exchanged the contents of one dict between threads, and lost its way when a second thread passed during an `__init__`; each thread now has its own dict, as in CPython. The same sessions measure this version; the figures will replace those of the README.
- **macOS on Apple processors**, by pull request 1, merged on 25 December: the same sources for both systems. [docs/macos.md](docs/macos.md) says how they are told apart, what was checked and what differs. Code for a system has to be run on it: the port's only fault on Linux was in a branch that a Mac never takes.
- **Three lots of 25 December**, measured as `c9c3b39` (99.49 % of CPython's tests as with CPython): a collector that comes in time and keeps within the limits of memory (`5dc10ee`); 25 differences of the language, `os.fork` and threads, the C API (`3ee2fc3`); cycles through C code, classes and types that were never freed (`4c92fc9`). Each was checked alone, then the three together. **The last three lots**, joined in `e30da26`: weak references that kept cycles alive, and a heap that only a running function holds; `msgspec`, memory that the system refuses to C code, and the turn (the GIL), which a thread now gives when another one asks for it; references, positions and frames as in CPython where the packages and the debuggers showed a difference. New subjects go to the two lasting sessions (`docs/next-speed.md`, `docs/next-language.md`).
- **Odoo**: both campaigns are over. Community: 24 groups of tests, 9,775 of 9,778 with CPython's result, on four versions one after the other (decided on 25 December: no last check of it on the final version); `website`, run once more on `c9c3b39`, passes whole within Odoo's limits of memory, 456 of 456. Enterprise, whose modules are added to Community's: 21 groups, 4,146 of 4,147; its database, 2,275 answers of the server and 58 steps in a browser. The one test that differs, `test_knowledge_article_commands_tour`, fails each time here and never with CPython: the same answers come in another order, probably because the server is slower (not proven). This repository is public and that code is not free: only numbers, names and differences in our own words are pushed.

## Start here

1. `lake build` (the first time takes long), `lake test`, `./test_conformance.sh`. The commands are in [CLAUDE.md](CLAUDE.md) and in the README, "Testing".
2. Read `CLAUDE.md`: the structure of the source and the rules of the code.
3. Then the page of the part that you touch. Each says how the part holds together, which rules cost us time to learn, what is not done and where to begin:

| Page | Subject |
| --- | --- |
| [docs/priorities.md](docs/priorities.md) | **read first**: the order of the aims, and what may not be done for speed |
| [docs/kernel.md](docs/kernel.md) | what Lean's kernel knows of the evaluator that runs: the monad, what never ends, theorems, what is still a hypothesis |
| [docs/resume.md](docs/resume.md) | how a program in Lean, translated from Python, hands a call to the interpreter and goes on: who owns what, how it refuses, the laws |
| [docs/language.md](docs/language.md) | tokenizer, compiler, evaluator, bytecode, `.pyc` files, tracing, `tracemalloc` |
| [docs/runtime.md](docs/runtime.md) | garbage collector, finalizers, threads, fork, signals, locales, sockets |
| [docs/c-api.md](docs/c-api.md) | C API, embedding, several interpreters, `numba` |
| [docs/packages.md](docs/packages.md) | `pip`, packages with native code, suites of packages |
| [docs/speed.md](docs/speed.md) | how speed is measured, fast paths, what remains; replacements of packages, leanSpec |
| [docs/odoo.md](docs/odoo.md) | Odoo 20 on the interpreter: what was compared, known differences, what it asks of an interpreter |
| [docs/macos.md](docs/macos.md) | macOS on Apple processors: how the two systems are told apart, what differs, what was checked |
| [docs/next-speed.md](docs/next-speed.md) | speed and memory: the next fourteen subjects, in order, with their measures |
| [docs/next-language.md](docs/next-language.md) | the differences from CPython that remain, each with a program, in order |
| [tests/final/README.md](tests/final/README.md), [tests/packages/README.md](tests/packages/README.md), [tests/odoo/README.md](tests/odoo/README.md) | how to make the final check again, from a fresh machine |
| [JOURNAL.md](JOURNAL.md) | what was done, day by day, and why |

`PLAN.md` is the plan of the first engine; it is kept as a record.

## Rules that hold everywhere

- **CPython 3.12.16 is the reference.** When a test and CPython disagree, the test is wrong. Expected outputs are recorded from CPython, never written by hand.
- **Never an invented result.** What is not supported raises a clear error.
- **What CPython writes in C is written in Lean; what it writes in Python is taken as it is.** `PythonLib/cpython` is never edited.
- **The former engine stays**: `LeanPython/Interpreter/{Eval,Types}.lean`, `Runtime*`, `Stdlib*` are imported by nothing and kept on purpose. `Interpreter/Eval.lean` does not compile since 21 December 2026 (`604b0f43`: three changes of `AST/Types.lean` that it did not follow); it is left as it is, on purpose.
- **A result belongs to the binary that gave it.** After a rebuild, run the checks again: the last lot had two faults that only this showed.
- **A crash that comes "sometimes" may be a fault of every run.** `tests/freed.py` builds an interpreter that refuses each use of a freed object; use it before you run a program a hundred times.
- **Memory that a loop does not lose may be lost all the same.** A loop that drops its result at once gets the same address again, and hides what a table keyed by addresses keeps: hold the last thousand results (`KEEP=1` of `tests/packages/leaks.py`). And 100,000 requests did not show a server that stopped at 120,000.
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
| **Values read before a call of Python code and written after it** | 22 of the 25 cases are as in CPython; three give another output: threads that share `iter(x)` or `reversed(x)` of an object with only `__getitem__`, and a `csv.writer` that the `__str__` of a field calls again (ours keeps the rows apart). Left: which thread gets which item is not said by CPython either, and the rows that it mixes are its own fault | [docs/next-language.md](docs/next-language.md) |
| **Memory of Odoo's server** | corrected: `website` passes within the limits; 1,015 MB resident at the most, 1,667 before. Left: 1.6 times CPython's memory at the end, and 2,190 MB of addresses for a limit of 2,560 in `sign` of Enterprise | [docs/odoo.md](docs/odoo.md), [docs/next-speed.md](docs/next-speed.md) |
| **Calls between C and Python** | `gevent.sleep(0)` takes 33 µs, 2 with CPython; an instance of `greenlet` 20 times CPython's time | [docs/next-speed.md](docs/next-speed.md) |

**Three old branches are on GitHub**: `stay`, `watchers` and `wt/vitesse-gen`. What they held has landed since, in another form (`Capi/Observe.lean` for the watchers): do not merge them.

### Without an end

Speed, and the remaining differences from CPython. They go on after the closing, version after version, each in a lasting session of its own: [docs/next-speed.md](docs/next-speed.md) and [docs/next-language.md](docs/next-language.md) are their lists.

## Expected failures

- **CPython's suite**: [`tests/cpython/known.txt`](tests/cpython/known.txt), one reason for each. None is a fault still to be corrected (`todo`); they are limits described in the README, or come from the way the suite is run.
- **`test_embed`**: none on Linux since the seed of `PyConfig` is taken; none on macOS either (`a169d97`).
- **leanSpec**: 29 tests that need the native prover `lean_multisig_py`; they fail with CPython too. They pass once it is installed (README, Testing; tried on macOS only).
- **Suites of packages**: README, [Packages with native code](README.md#packages-with-native-code).
