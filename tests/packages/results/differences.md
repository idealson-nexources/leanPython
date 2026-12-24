# Differences from CPython, and their causes

Commit `85c881c` (code of `ed43d48`). To be completed after each step.

| Step | What differs | Cause | Kind |
|---|---|---|---|
| sources, Pillow | its program stopped: `encoder libtiff not available` | `libtiff-dev` was missing on the machine; CPython 3.12.13 with Pillow compiled there stops with the same message. With `libtiff-dev`: ok. `setup.sh` is corrected | conditions |
| sources, numpy | last digit of `a @ a.T`: 1.2653061224489797, and 1.2653061224489794 in `numpy.out` | no BLAS on the machine: numpy's own loop adds one product after the other, the wheel uses OpenBLAS. The plain sum made with CPython's floats gives ...797. The same build with CPython is still to be made | conditions, to be proved |
| suite, multidict | 11 failures (13 expected): 10 for the names of keyword arguments, 1 for the references of a text | names of keyword arguments are plain texts here (README). `test_from_kwargs_with_an_equal_str_subclass_key[ci-c-*]` passes in the whole suite and fails alone, see below. So the two of the 13 that pass now are `[ci-c-False]` and `[ci-c-True]` | limit of the README, and a fault |
| suite, greenlet | 172 run, `test_issue251_issue252_need_to_collect_in_background` fails | the main greenlet of a finished thread is kept (README) | limit |
| suite, Pillow | first run: no test played, `test_imagetk.py` could not be read | there is no Tcl on the machine, and `import tkinter` raised `NotImplementedError`, not `ImportError`: see below. `setup.sh` now installs `libtk8.6`; the suite is run again | **fault** |
| suite, gevent | `test__socket`: `test_sendall_timeout` takes 0.32 s, its limit is 0.21 s | known: slower than the limit. To be run again alone | speed |
| suite, gevent | `test__all__` (528 tests, 552 expected), `test__core` and `test__execmodules` (more tests skipped) | `cffi`, which gevent's libuv loop needs, was not in the list of `suites.txt`. CPython without `cffi` on this machine gives the same three lines, with `cffi` 552 tests and 1 skipped in the two others. The list is corrected, the suite is run again | conditions |
| suite, gevent | `test__core`, `test__core_timer`: one error, one failure in CPython's reference, none here | `test__core` passes with CPython on this machine too: the reference holds a failure that does not come each time | CPython's |
| suite, cryptography | `test_ocsp`: 87 pass, CPython's reference has 86 and 1 error | with CPython on this machine 87 pass: the error of the reference did not come again. The other 95 files are the same | CPython's |

## A module whose system library is missing

`import-without-library.py`, here. Without Tcl, `import tkinter` raises `ModuleNotFoundError`, as it should, until `importlib` is loaded; then `NotImplementedError:
Tcl_FindExecutable() is not available on this platform`. The condition (`nativeCond`) is asked by the fast import (`VM/Eval.lean`), not by `_imp.is_builtin`
(`VM/Lib/Marshal.lean`). By reading, not tried: the same for `_ssl`, `_sqlite3`, `_curses`, `_ctypes`, `_gdbm`, `_dbm`, `readline`, `_uuid`. A program
that writes `try: import tkinter` / `except ImportError` stops, in a container without Tcl.

## Two names of the same text after `**`

`kwargs-same-text.py`, here: a dict with the keys `"a"` and `K("a")` (a class of `str` with another hash), given after `**`. CPython gives both to the
function, traced or not. Here the usual way keeps one of the two values and says nothing; when a trace function is set, the bytecode
(`kwOf` in `VM/Bytecode/Run.lean`) raises `TypeError: got multiple values for keyword argument 'a'`. Why pytest takes the second way when the
file runs alone is not known.
