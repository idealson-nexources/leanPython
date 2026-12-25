LeanPython is slower than CPython. It takes **2.9 times** the processor time, and 2.34 times the instructions, which hardly depend on the machine's load: geometric means over 64 programs, version `85c881c`. The CPython of all these comparisons is 3.12.13, built with `--enable-optimizations --with-lto --enable-bolt`. Nothing else ran on the machine. Instructions serve to follow the progress: 3.34 on `4af8d7a`, 2.94 on `0473b62`, 2.88 on `334b1d7`, all on 23 December, 2.85 on `f033321`. Each program starts just after a full garbage collection, which is not counted, in both interpreters: the collections counted are those that its own allocations cause. By kind of program, against CPython (mean, then the least and the greatest):

| Kind of program | Time | Instructions |
| --- | --- | --- |
| Sorting, very large integers | 0.45 (0.20 to 0.79) | 0.41 (0.15 to 0.81) |
| Regular expressions, `textwrap` | 1.2 (0.20 to 6.1) | 1.1 (0.19 to 6.0) |
| Compiling and `exec`, creating classes, splitting, joining and replacing text, slices, large bytes and integers, named tuples | 1.4 (0.74 to 2.2) | 1.2 (0.74 to 1.7) |
| Sets, counters, dicts, `groupby`, `lru_cache`, sorting with a key, garbage collection | 1.8 (0.32 to 6.2) | 2.0 (0.81 to 4.0) |
| `%` formatting, f-strings, `str.format`, `json.dumps`, base64, SHA-256, encodings, random numbers | 4.3 (2.1 to 8.1) | 2.7 (1.6 to 4.0) |
| Reading text files, `csv`, `json.loads`, `datetime`, `struct`, `pickle` | 4.6 (2.3 to 7.5) | 3.5 (2.0 to 5.0) |
| Small loops in Python: matrices, queens, `shuffle`, `heapq` | 5.0 (3.4 to 5.9) | 4.2 (3.7 to 4.7) |
| Modules in pure Python: `ast`, `tokenize`, `inspect`, `dataclasses`, `enum`, `difflib`, `copy`, `json` with `indent`, `pickle` | 5.8 (3.0 to 11.1) | 4.2 (1.9 to 6.9) |
| `itertools.chain` and `product` | 6.5 (5.3 to 7.9) | 4.6 (3.9 to 5.3) |
| `decimal` | 10.9 | 7.0 |
| Generators and coroutines, for each value (7 programs that are not among the 64) | | 4.7 (1.7 to 8.1) |
| The first garbage collection with `asyncio`, `unittest` and `json` loaded | 5.2: 32 ms against 6.1 | |
| One more collection when nothing has changed | 0.50: 1.2 ms against 2.4 | |
| A second interpreter that imports `asyncio`, made and ended | 2.2: 128 ms against 57 | |
| Calls between Python and C: `a + a` with two small numpy arrays | 8.8: 3.7 µs against 0.42 | |
| An instance of a Python class based on a class in C (`greenlet`) | 19.7: 3.6 µs against 0.18 | |
| `a + a` with a million elements, where the work is in C | 0.65: 0.63 ms against 0.96 | |

| Memory at most | Against CPython |
| --- | --- |
| An empty program | 4.4: 48 MB against 10.7 |
| Small objects: trees, tuples, numbers, a dict | 3.8: 54 MB against 14.1 |
| Objects of many sizes, made and dropped in disorder | 2.3: 156 MB against 66 |
| Objects of several threads | 4.0: 96 MB against 24 |

- **Start**: 17 ms against 12 for an empty program (1.7 times the instructions), 151 against 72 with `asyncio`, `unittest` and `json` imported.
- **Installation**, in seconds: `python -m venv` 2.2 against 2.4; `pip install --no-binary :all: markupsafe`, which builds `setuptools` too, 9.6 against 3.9; the same again, with the wheel that `pip` kept, 1.3 against 0.49.
- **Passwords**, in milliseconds: PBKDF2 with SHA-256, 87,000 rounds, 25 against 15.8; `scrypt` with n = 16,384, 43 against 36. With OpenSSL in both.
- **leanSpec**, in processor time, `xmss/test_interface.py` (11 tests), whose functions `numba` compiles under CPython. With our replacements, where they run as they are: 62 s. With the packages of PyPI: without `numba`, 151 s against 17.1; with it, LeanPython fails, and CPython takes 9.4 s the first time, when it compiles, and 3.6 afterwards. The 722 tests of its types: 1.3 s with our replacements, 7.7 s against 2.2 with the packages of PyPI.
