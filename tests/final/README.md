# The final measure: all of CPython's suite, with a reason for each difference

What these scripts did for commit `acc1534`, so that it can be done again for a later version. They were written for one machine: the
folders are settings now, but the whole has not been run from a fresh clone yet.

**What must be prepared once**, in the folder `FINAL_WORK` (default `.lake/final`):

- `cpython/`: the sources of CPython 3.12.16; `ct/`: its folder `Lib`, with `test`, in a copy without any `.pyc` file;
- a CPython 3.12.16 built from these sources, called PYTHON below;
- `rehearsal/` (optional): the folder of an earlier pass, for `sort.py`.

**Steps.** Note the hash of the binary: a result belongs to the binary that gave it.

1. *Freeze.* A clean checkout that nobody touches (`WT`, default: this repository), `lake build` and `tools/libpython.py` in it.
2. `embed.sh BUILD PREFIX` installs that build under PREFIX and links CPython's program `_testembed` with its `libpython3.12`. Without it 66 of the 71 tests of `test_embed` are skipped.
3. `limits.py ../../README.md`: each reason of kind `limit` in `tests/cpython/known.txt` must have its line in the README.
4. `EMBED=PREFIX final.py run our BINARY`, and `final.py run cpy PYTHON` once: 669 parts, three at a time (`JOBS`), each in a folder of its own with a time limit. CPython's test modules in C are compiled for the binary, and a cache is filled by importing each part first. A part that crashes is run class by class. It may be stopped and started again.
5. `sort.py`, at any time during the pass: the failures here that CPython does not have, by reason. Nothing may stay without a reason: that is a regression, or something new.
6. `final.py slow PYTHON`: the tests that exceeded their time, alone, with both interpreters. Then, on a machine that does nothing else, `test_hashlib.HashLibTestCase.test_sha256_update_over_4gb` and `test_set.TestFrozenSet.test_hash_effectiveness`.
7. `PYC=1 OUT=other ONLY='^test_ctypes|^test_tracemalloc$|^test_sys_settrace$' final.py run our BINARY`, then `two.py OUT other`: the same with a `.pyc` beside each file.
8. `user/user.sh`: 61 files as an ordinary user, with 28 locales, because the pass runs as root and without locales. It needs root, and locales made with `localedef` in `/tmp/nr/loc`; its head says how `/tmp/nr` is laid out. Then `tests/locales.py BINARY PYTHON`: no difference is expected.
9. `final.py table`: what passes, fails, is skipped or has no result, against CPython.

**The rest of the check**: `lake test`, `./test_conformance.sh` (also with `LEANPYTHON_GCCHECK=1`), `tests/capi/run.sh`, `tests/embed.sh`, `tests/replacements.sh`, `tests/packages.sh`, `tests/packages/many.py`, leanSpec's scripts and its own suite (`CLAUDE.md`), a build from a fresh clone, and last the speed, on a machine that does nothing else.
