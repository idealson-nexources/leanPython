# The final measure: all of CPython's suite, with a reason for each difference

Everything starts from a clone of this repository, in an Ubuntu 24.04 container, as root, with 25 GB of disk, Ubuntu's archive, github.com and PyPI. Nothing else has to be there.

## What to run, in this order

1. The commit to measure, in a worktree of its own that nobody touches until the end, and the interpreter in it. The last line of `build.sh` is the hash of the binary: a result belongs to that binary.

   ```bash
   git worktree add ../measured COMMIT && ../measured/tests/build.sh
   ```

2. What the measure needs: Ubuntu's packages, CPython 3.12.16 and its suite, its recorded results, an ordinary user's folder with 28 locales.

   ```bash
   tests/final/setup.sh
   ```

3. The measure. Nothing else may run meanwhile. Each step can be run again by itself (`measure.sh STEP …`); `suite` goes on where it was stopped.

   ```bash
   WT=../measured tests/final/measure.sh
   ```

4. Read `sort.md`, then write in `tests/cpython/known.txt` a reason for each failure that has none, or report it: it is a regression, or something new. After a change of `known.txt`: `WT=../measured tests/final/measure.sh sort table user`.

The steps of `measure.sh`, and what each leaves in `tests/final/results` (`RESULTS`), to be committed after each step that is done:

| step | what it does | file |
|---|---|---|
| | the commit, the hash of the binary, the machine; when each step began | `about.txt`, `steps.txt` |
| `limits` | each reason of kind `limit` in `known.txt` has its line in the README | `limits.txt` |
| `embed` | `tools/libpython.py`, then `embed.sh`: installs the build, links CPython's `_testembed` with its `libpython3.12`; without it 66 of the 71 tests of `test_embed` are skipped | |
| `suite` | `final.py run our`: 669 parts, three at a time (`JOBS`), as root, without locales; what crashes is run again class by class | |
| `slow` | the tests that exceeded their time, alone, with both interpreters | `slow.txt`, `slow.jsonl` |
| `pyc` | the parts that a `.pyc` beside each file changes, with `.pyc` files | `pyc.txt` |
| `user` | 61 files as an ordinary user with 28 locales, compared with CPython's | `user.log`, `user.txt` |
| `locales` | `tests/locales.py`: no difference is expected | `locales.txt` |
| `sort` | the failures that CPython does not have, by reason, and what changed since commit `acc1534` | `sort.md` |
| `table` | what passes, fails, is skipped or has no result, against CPython; the percentage | `table.md` |
| `rest` | the project's own tests: conformance (also with `LEANPYTHON_GCCHECK=1`), extensions, embedding, replacements, leanSpec, `lake test` | `rest.txt`, `rest-*.txt` |
| `big` | two tests that need gigabytes and minutes, with both interpreters | `big.txt` |
| `speed` | `tests/speed/speed.py`, against CPython 3.12.13 built with PGO; it waits for a calm machine | `speed/` |
| `results` | all results, compressed, and the logs of what is not as with CPython | `our.jsonl.xz`, `our.about.jsonl`, `suite.log.xz`, `logs.tar.xz` |

One test alone, without a limit, with both interpreters: `WT=../measured tests/final/alone.sh test_math.MathTests.test_sumprod_stress`.

The packages of PyPI are measured by `tests/packages/final.sh`, not here.

## Settings

`WT`: the worktree that is measured; the scripts, `known.txt` and the results are those of the clone where `measure.sh` stands. `FINAL_WORK` (default `.lake/final`): where everything is prepared. `FINAL_USER` (default `/tmp/nr`): the ordinary user's folder, which cannot be below `/root`. `LEAN_HOME` (default `~/lean`): the toolchain. The head of each script gives the others.

`FINAL_WORK` holds `cpython/` (sources, never built), `python/` (the same, built), `ct/` (only a link `test` to the suite: the rest of `Lib` would hide the library inside the binary), `cpy.jsonl` (CPython's results) and `rehearsal/` (the pass before this one, for `sort.py`).

## The results of CPython

`reference/` holds them, so that they need not be made again:

- `cpython-3.12.16.jsonl.xz`: the 669 parts with CPython 3.12.16 (tag `v3.12.16`, `./configure` without options, gcc 13.3.0), on 23 December 2026, Ubuntu 24.04, 4 processors, 15 GB, as root, without IPv6, `_tkinter`, locales or a network beyond GitHub and PyPI. On a machine that has one of these, more tests run than CPython did: make the reference again with `OUT=… python3 tests/final/final.py run cpy .lake/final/python/python`.
- `user-cpython-3.12.16.tar.xz`: what CPython said for the 61 files of `user/names`; again: `user/user.sh cpy`.
- `acc1534.jsonl.xz`: LeanPython at commit `acc1534` (24 December 2026): 618 of 669 parts as CPython, 99.39 % of its 42,871 tests.
