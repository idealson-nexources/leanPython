# Packages: pip, setuptools, native code, PyPI

The figures and the table of the ten packages are in README ("Installing packages"), the 133 others in `tests/packages/PACKAGES.md`. This page: how to check, the rules, what remains.

## How it is checked

- `tests/packages/pip.sh [package ...]`: what a user does. New environment, wheels of PyPI, the program `tests/packages/NAME.py`, its output against `NAME.out` (recorded with CPython 3.12).
- `tests/packages.sh [name ...]`: pip, setuptools, wheel, build backends, editable installs, headers (functions `t_*`), then the packages of `tests/packages/matrix.txt` compiled from source. `MODE=wheel` takes wheels, `SUITE=1` adds the suites whose command is in the last column of the matrix (none is given for psycopg2, cryptography, numpy). What it needs from the system is in README.
- `tests/packages/many.py OUT INTERPRETER CPYTHON`: the 133 packages, one use each (`many.txt`), against the same version in CPython.
- `tests/packages/capi/run.sh` and `tests/capi`: the C API without any package.
- `tests/packages/final.sh`: all of this for one commit, and the suites of the packages of `suites.txt`, from a new container: [its README](../tests/packages/README.md). `suite.py` runs a suite file by file and compares the counts with CPython's, kept in `tests/packages/suites/` for pandas, numpy and cryptography.

## Rules

- An import proves nothing. A package counts when one real use gives CPython's output and exit status. numpy once loaded and gave wrong numbers without a message.
- What fails is run with CPython first, same version, same order, same machine. pandas: 105 failures and 116 errors are CPython's too.
- One process per file for a suite: a crash hides every test after it. Then the whole suite in one process too: lost references and memory show only there.
- To compile again, turn off pip's cache (`PIP_NO_CACHE_DIR=1`): `--no-binary` does not stop pip from using a wheel that it built earlier, perhaps with another binary.
- Unset `LEANPYTHON_REPLACEMENTS`, `LEANPYTHON_LIB` and `PYTHONPATH`: the first shows our replacements of numpy, pydantic, etc. in place of the real ones.
- Start a suite where the installed package is found, not the unpacked sources, which have no compiled module (lxml: the matrix copies them in). `-P` when the program has the name of the package.
- Time limits must end the children too, and memory needs a limit (`ulimit -v`): a wrong size read by C code can ask for all of it.
- PyPI moves. If an output changes with a new version, record it again with CPython; do not edit it.
- Differences that are limits, not faults: `is` between equal numbers or texts (and NaNs), their reference counts, the class of names of keyword arguments, `id()` as an address for classes, lists, tuples and functions.
- A fault found in a package gets a small case in `tests/capi`, without the package.
- `msgspec`: its own unit tests are the best check of slots, metaclasses and buffers. 0.23.0 on `c38151e`: 7,509 of 7,522 pass. The 13 others ask whether equal texts are one object or several (`test_decode_dict_string_cache`), or count the references of a text or a number (`test_decode_struct`, `test_vartuple_lengths`): limits, in README.

## What remains, in this order

1. pandas: the whole suite was run on `85c881c` (22 minutes, three files at a time). The three faults that it showed are corrected (`refcount-setitem.py`, `tzinfo-pickle.py`, `in-not-iterable.py` of `tests/packages/results/` give CPython's output, and `pandas-false-warning.py` with pandas 3.1.2), as are `import-without-library.py` and `kwargs-same-text.py`; the suite itself was not run again.
2. The ten packages compiled from source on the last version, and `many.py` on it: PACKAGES.md names the commit that it was made with.
3. Suites never run: scipy, scikit-learn, pyarrow, SQLAlchemy, aiohttp, protobuf, pydantic-core. A guess: they will find faults, as those of pandas and multidict did after their short programs passed.
4. With `LEANPYTHON_LIB` set and `importlib` loaded, `sysconfig.get_makefile_filename()` called before any variable is read does not give the right file.
5. Calls between Python and C are the slowest part of native packages: figures in README ("Speed").
