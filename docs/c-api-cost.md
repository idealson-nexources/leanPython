# What a call of the C API costs

A study made before any code, on 26 December 2026, of the version `46ead32`. It answers three questions: what the most frequent calls cost here and in CPython 3.12.16, where the instructions go, and what each way of
doing better could bring, for `black` compiled by mypyc and for Odoo's server.

## How it was measured

- `black` 26.12.0 (wheel of PyPI, compiled) formats its own `comments.py` once; the same run without formatting is taken away. Instructions counted by callgrind, `PYTHONHASHSEED=0`. **11.9 G instructions here, 2.1 in CPython** (5.7 times).
- Calls: those that `black`'s compiled code makes, the same number on both sides but for `_Py_Dealloc`. A cost includes all that happens below the call: the end of an object ends what it held.
- Where they go: the instructions of a function alone (`--toggle-collect`), sorted by the name of the C function that runs. The sorting is ours. "Lean" is the counting of references and the small objects of Lean, whatever they are for.
  For `_Py_Dealloc`, which calls itself, this covers two thirds of its cost only.
- Odoo's server: the phases of `tests/odoo/drive.sh`, start included, `perf`, 3,635 samples: a share of 1 % is known to about 0.3.

## The calls

| Call | how many | here | CPython | share of the 11.9 G |
| --- | --- | --- | --- | --- |
| `_Py_Dealloc` | 2,024,000 | 1,410 | 215 | 24.0 % |
| `PyLong_FromLong` | 1,421,000 | 105 | 56 | 1.3 % |
| `PyTuple_New` | 479,000 | 254 | 119 | 1.0 % |
| `PyUnicode_New` | 354,000 | 508 | 124 | 1.5 % |
| `PySet_Contains` | 344,000 | 1,508 | 243 | 4.4 % |
| *less frequent, but dearer:* | | | | |
| `PyObject_VectorcallMethod` | 324,000 | 3,866 | 547 | 10.5 % |
| `PyDict_SetItem` | 229,000 | 2,567 | 250 | 4.9 % |
| `PyUnicode_Substring` | 216,000 | 2,049 | 157 | 3.7 % |
| `PyObject_GetAttr` | 252,000 | 1,669 | 604 | 3.5 % |
| `PyDict_GetItemWithError` | 282,000 | 1,249 | 153 | 3.0 % |
| `PyObject_GetIter` | 118,000 | 2,777 | 105 | 2.8 % |

The most frequent are not the dearest: three of the first five make a block and stay in C, at two to four times CPython's cost.

## Where the instructions go, in % of each call

| | turn, and what both sides show each other | references that wait | from block to value | from value to block | table and end of blocks | `malloc`, `free` | exceptions | Lean | the work itself |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `_Py_Dealloc` | 0 | 9 | 0 | 6 | 44 | 16 | 0 | 20 | 5 |
| `PyLong_FromLong` | 0 | 0 | 0 | 0 | 0 | 73 | 0 | 0 | 27 |
| `PyTuple_New` | 0 | 0 | 0 | 0 | 0 | 71 | 0 | 0 | 29 |
| `PyUnicode_New` | 0 | 0 | 0 | 0 | 0 | 35 | 0 | 24 | 41 |
| `PySet_Contains` | 10 | 1 | 8 | 1 | 2 | 2 | 0 | 27 | 48 |
| `PyObject_VectorcallMethod` | 4 | 0 | 10 | 12 | 2 | 6 | 0 | 33 | 32 |
| `PyDict_SetItem` | 21 | 0 | 12 | 6 | 1 | 1 | 0 | 27 | 31 |
| `PyUnicode_Substring` | 7 | 0 | 2 | 22 | 3 | 9 | 0 | 35 | 21 |
| `PyObject_GetAttr` | 5 | 0 | 13 | 10 | 2 | 6 | 1 | 15 | 48 |
| `PyDict_GetItemWithError` | 10 | 0 | 10 | 12 | 0 | 1 | 4 | 23 | 40 |

"The work itself" includes hashing and names, and closures. Two suspects are cleared: looking whether there is an exception costs nearly nothing, and references that wait 3 % of the whole since `poolDrop` was corrected. The passage
of the turn and of what both sides show each other is 7 % of the whole.

## Three ways

**A. Blocks from lists of free ones.** 3.1 million blocks are made with `calloc` and freed: 988 M instructions, 8.3 %. The `calloc` of glibc 2.39 does not use the cache that each thread has for `malloc`. *Measured*, with a `calloc` put in front
(`LD_PRELOAD`: `malloc`, then zeros): −2.8 % of the instructions, −1.6 % of the time of 23 tests of `black` (8.57 s to 8.42); `lxml` and `psycopg2`: −1 % or less. Lists of our own by size, as CPython has: −7 % at the very best.

**B. More functions that never leave C** (`Direct.lean`): `PySet_Contains`, `PySet_Add`, `PyUnicode_Substring`, `PyObject_GetIter`, comparisons of texts and numbers, methods of `str` and `list` by `PyObject_VectorcallMethod`; then the two of dicts.

**C. A short end for the blocks that a value stands behind.** `PyLean_dealloc` has a short way for blocks that Lean never saw; all others go through some thirty questions, for any type. One way for each frequent type: text, tuple, list, instance.

What B and C would bring is an *estimate*, not a measure: the calls of the first table (and four like them) brought to 4 times CPython's cost (likely), or to 2 times (the best that can be hoped for).

| | `black`, one file | at best | Odoo's server, at the very most |
| --- | --- | --- | --- |
| A. blocks | −3 % (measured) | −7 % | 1.7 % |
| B. direct, without dicts | −13 % | −20 % | about 1 % |
| B. the two of dicts | −5 % | −6 % | 0.5 % |
| C. end of blocks | −11 % | −17 % | about 1.2 % |
| all, not counted twice | about −30 %: 4 times CPython in place of 5.7 | about −45 %: 3 times | 4 % |

## What was done, and what it brought

On 26 December, A in its simple form, then C for three types (`eb3d4be`, `8cbc5f6` to `9f19ba5`). `black`, one file, millions of instructions:

| | | against the step before |
| --- | --- | --- |
| before | 11,913 | |
| A: small blocks by `malloc` and zeros | 11,500 | −3.5 % |
| C: texts, frames that leave the pool, tuples, lists | 10,968 | −4.6 % |

**The estimate for C (−11 %) was more than twice too high.** For texts alone it held (156 M of the 191 foreseen: about 700 instructions, now 425), but the cost of `_Py_Dealloc` includes what is not ours to shorten: the values of Lean that end with the blocks,
the `tp_dealloc` of the extensions, and ends that wait and come 2,048 at a time. Dicts, sets and objects of C keep the long way. `lxml` gains 4 % in all, `psycopg2` 2 %; the 64 programs of `tests/speed` do not change. In time the 23 tests of `black` gain a few per cent at
most, less than one run differs from the next. B was not begun; its estimate, made in the same way, should be taken with the same doubt.

## Odoo's server gains little

9.8 % of its time is spent in our C API, of which 1.7 % in `malloc` and `free`; the extensions themselves take 1.7 %, and PostgreSQL's answers 1.5 %. No function of the API reaches 1 %, but the end of blocks (1.2 %).
The counting of references and the small objects of Lean take 21 % of the whole server: that is where its time is, and it belongs to the interpreter, not to the C API.

## Advice

1. **A, the simple form first**: a few lines, measured, for all extensions. Lists of our own only if this does not suffice.
2. **C, then B without dicts**: together about a quarter of `black`'s instructions. This should bring the compiled `black` (8.0 s) near the one in pure Python (6.7 s) or below; not certain, since the tests also run code that is not compiled.
3. **The two functions of dicts last**, once the layout of `Dict` is settled: C code that reads it must change with it.
4. **Not for Odoo**: whoever wants a faster server should look at the interpreter.

The risk of B and C: C code that reads the values of Lean depends on their layout, and the end of a block is where the faults of memory were. Each step needs `tests/capi` with and without `LEANPYTHON_GCCHECK=1`, `test_leak.py`, and the suites of `gevent` and `lxml`.
Not studied: `mypy`, `numpy`, macOS (another `calloc`).
