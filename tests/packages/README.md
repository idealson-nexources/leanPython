# Checks of packages of PyPI

`PACKAGES.md` is the result for 133 packages. `docs/packages.md` has the rules. This page: the final measure, from a clone of this repository, in an Ubuntu 24.04 container, as root, with 25 GB of disk, Ubuntu's archive, PyPI, crates.io and github.com. Nothing else has to be there.

## What to run, in this order

1. The commit to measure, in a worktree of its own that nobody touches until the end, and the interpreter in it. The last line of `build.sh` is the hash of the binary: a result belongs to that binary.

   ```bash
   git worktree add ../measured COMMIT && ../measured/tests/build.sh
   ```

2. Ubuntu's packages, CPython 3.12.13, the sources of the packages whose suite is run:

   ```bash
   tests/packages/setup.sh
   ```

3. The measure. Each step can be run again by itself (`final.sh STEP …`), for some names with `N="lxml pillow"`.

   ```bash
   WT=../measured tests/packages/final.sh
   ```

4. Compare with the last column of `suites.txt`. A test that fails here and not with CPython is a regression, or something new: run it with CPython first, same version, same machine. Then write the results in `own-tests.txt`, run `final.sh many` again (it only makes the table) and put its `PACKAGES.md` in place of the one here.

The steps of `final.sh`, and what each leaves in `tests/packages/results` (`RESULTS`), to be committed after each step that is done:

| step | what it does | file |
|---|---|---|
| | the commit, the hash of the binary, the machine; when each step began | `about.txt`, `steps.txt` |
| `pip` | `pip.sh`: ten packages with native code, from wheels, one program each | `pip.txt` |
| `tools` | `packages.sh`: pip, setuptools, wheel, build backends, editable installs, headers | `tools.txt` |
| `many` | `many.py`: 133 packages, one program each, against the same version with CPython 3.12.13 | `many.txt`, `PACKAGES.md` |
| `suites` | the own tests of the packages of `suites.txt`, each installed in a new environment; for cryptography, gevent, numpy and pandas each file is compared with CPython's counts; psycopg2 gets a PostgreSQL server of its own | `suites.txt`, `suite-*.txt`, `suite-*.all` |
| `sources` | the ten packages of `matrix.txt` compiled from source, one program each; with `SUITE=1`, their own tests too | `sources.txt` |
| `results` | the logs | `logs.tar.xz` |

Settings: `WT`, the worktree that is measured; `FINAL_WORK` (default `.lake/final`), `JOBS` (default 3), `T` (seconds for one suite or one build, default 5400).

Two more checks, by hand: `many.py OUT INTERPRETER CPYTHON --warnings default` (or `always`) runs the 133 programs without `-W ignore` and compares stderr too; `threads.sh OUT INTERPRETER CPYTHON` has 8 threads
use six native packages on the same objects (`threads.py NAME 0`: what each job loses of memory).
`leaks.py OUT INTERPRETER CPYTHON` makes 220 usual operations (`leaks.txt`: 28 packages and the standard library) again and again, each in its own process, and says which keep memory: about an hour and a half (estimated). With `KEEP=1`
all that the calls of the last 1000 turns gave is held: without it an operation takes the same addresses again and again, which hides what is kept by address.
`servers.py OUT INTERPRETER CPYTHON` keeps eight servers busy (`http.server`, `socketserver`, gevent's `StreamServer` and `pywsgi`, aiohttp, uvicorn with and without uvloop, a psycopg2 pool): 100,000 requests each, 300,000 for gevent (a fault stopped `StreamServer` after 120,000 only),
every answer compared with CPython's, and the memory, threads and open files of the server after each tenth.
`threads`, `servers` and `leaks` are also steps of `final.sh`, between `sources` and `results`.

## The results of CPython

`suites/{cryptography,numpy,pandas}.txt`: the counts of each file, with CPython 3.12.13 and the versions that their first line gives, on 23 December 2026 (Ubuntu 24.04, 4 processors, 15 GB, as root). pandas has 106 failures and 116 errors of its own there. The head of `suite.py` says how to make them again. `suites/gevent.txt`: a line for each file, gevent 26.9.0, made by `suites/gevent.sh`; six files do not end with status 0 with CPython either. `NAME.out`: what each program `NAME.py` prints with CPython 3.12.
