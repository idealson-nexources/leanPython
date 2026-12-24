# Differences from CPython, and their causes

Commit `85c881c` (code of `ed43d48`). To be completed after each step.

| Step | What differs | Cause | Kind |
|---|---|---|---|
| sources, Pillow | its program stopped: `encoder libtiff not available` | `libtiff-dev` was missing on the machine; CPython 3.12.13 with Pillow compiled there stops with the same message. With `libtiff-dev`: ok. `setup.sh` is corrected | conditions |
| sources, numpy | last digit of `a @ a.T`: 1.2653061224489797, and 1.2653061224489794 in `numpy.out` | no BLAS on the machine: numpy's own loop adds one product after the other, the wheel uses OpenBLAS. The plain sum made with CPython's floats gives ...797. The same build with CPython is still to be made | conditions, to be proved |
| suite, multidict | 11 failures (13 expected): 10 for the names of keyword arguments, 1 for the references of a text | names of keyword arguments are plain texts here (README). `test_from_kwargs_with_an_equal_str_subclass_key[ci-c-*]` passes in the whole suite and fails alone, see below | limit of the README, and a fault |
| suite, greenlet | 172 run, `test_issue251_issue252_need_to_collect_in_background` fails | the main greenlet of a finished thread is kept (README) | limit |

## Two names of the same text after `**`

`kwargs-same-text.py`, here: a dict with the keys `"a"` and `K("a")` (a class of `str` with another hash), given after `**`. CPython gives both to the
function, traced or not. Here the usual way keeps one of the two values and says nothing; when a trace function is set, the bytecode
(`kwOf` in `VM/Bytecode/Run.lean`) raises `TypeError: got multiple values for keyword argument 'a'`. Why pytest takes the second way when the
file runs alone is not known.
