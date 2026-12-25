LeanPython is slower than CPython. It takes **3.1 times** the processor time, and 2.32 times the instructions, which hardly depend on the machine's load: geometric means over 64 programs, version `7234f46`. The CPython of all these comparisons is 3.12.13, built with `--enable-optimizations --with-lto --enable-bolt`. Nothing else ran on the machine. Instructions serve to follow the progress: 3.34 on `4af8d7a`, 2.94 on `0473b62`, 2.88 on `334b1d7`, all on 23 December, 2.85 on `f033321`. Each program starts just after a full garbage collection, which is not counted, in both interpreters: the collections counted are those that its own allocations cause. By kind of program, against CPython (mean, then the least and the greatest):

| Kind of program | Time | Instructions |
| --- | --- | --- |
| Sorting, very large integers | 0.51 (0.30 to 0.71) | 0.41 (0.15 to 0.81) |
| Compiling and `exec`, creating classes, splitting, joining and replacing text, slices, large bytes and integers, named tuples | 1.3 (0.46 to 2.5) | 1.2 (0.74 to 1.7) |
| Regular expressions, `textwrap` | 1.7 (0.27 to 10.1) | 1.1 (0.19 to 5.9) |
| Sets, counters, dicts, `groupby`, `lru_cache`, sorting with a key, garbage collection | 1.9 (0.30 to 8.8) | 2.0 (0.83 to 3.9) |
| `%` formatting, f-strings, `str.format`, `json.dumps`, base64, SHA-256, encodings, random numbers | 3.9 (2.1 to 12.5) | 2.7 (1.7 to 4.0) |
| Reading text files, `csv`, `json.loads`, `datetime`, `struct`, `pickle` | 4.7 (2.4 to 8.9) | 3.4 (2.0 to 4.9) |
| Modules in pure Python: `ast`, `tokenize`, `inspect`, `dataclasses`, `enum`, `difflib`, `copy`, `json` with `indent`, `pickle` | 5.9 (2.7 to 15.3) | 4.1 (1.9 to 6.9) |
| Small loops in Python: matrices, queens, `shuffle`, `heapq` | 6.4 (5.3 to 7.8) | 4.1 (3.6 to 4.5) |
| `itertools.chain` and `product` | 9.9 (7.6 to 12.9) | 4.5 (3.9 to 5.3) |
| `decimal` | 15.9 | 6.0 |
| Generators and coroutines, for each value (7 programs that are not among the 64) | | 4.8 (1.7 to 8.5) |
| The first garbage collection with `asyncio`, `unittest` and `json` loaded | 7.8: 35 ms against 4.6 | |
| One more collection when nothing has changed | 0.88: 1.6 ms against 1.9 | |
| A second interpreter that imports `asyncio`, made and ended | 2.4: 134 ms against 56 | |
| Calls between Python and C: `a + a` with two small numpy arrays | 4.9: 3.6 µs against 0.74 | |
| An instance of a Python class based on a class in C (`greenlet`) | 11.5: 3.6 µs against 0.31 | |
| `a + a` with a million elements, where the work is in C | 1.3: 0.83 ms against 0.64 | |

| Memory at most | Against CPython |
| --- | --- |
| An empty program | 4.4: 47 MB against 10.8 |
| Small objects: trees, tuples, numbers, a dict | 3.8: 53 MB against 14.0 |
| Objects of many sizes, made and dropped in disorder | 2.3: 155 MB against 66 |
| Objects of several threads | 3.9: 94 MB against 24 |

- **Start**: 22 ms against 16 for an empty program (1.7 times the instructions), 196 against 93 with `asyncio`, `unittest` and `json` imported.
- **Installation**, in seconds: `python -m venv` 2.8 against 3.1; `pip install --no-binary :all: markupsafe`, which builds `setuptools` too, 12.5 against 4.6; the same again, with the wheel that `pip` kept, 1.7 against 0.59.
- **Passwords**, in milliseconds: PBKDF2 with SHA-256, 87,000 rounds, 39 against 20; `scrypt` with n = 16,384, 45 against 51. With OpenSSL in both.
- **leanSpec**, in processor time, `xmss/test_interface.py` (11 tests), whose functions `numba` compiles under CPython. With our replacements, where they run as they are: 69 s. With the packages of PyPI: without `numba`, 157 s against 12.1; with it, LeanPython fails, and CPython takes 10.0 s the first time, when it compiles, and 4.1 afterwards. The 722 tests of its types: 1.0 s with our replacements, 10.8 s against 2.8 with the packages of PyPI.
