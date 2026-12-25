LeanPython is slower than CPython. It takes **2.8 times** the processor time, and 2.30 times the instructions, which hardly depend on the machine's load: geometric means over 64 programs, version `e30da26`. The CPython of all these comparisons is 3.12.13, built with `--enable-optimizations --with-lto --enable-bolt`. Nothing else ran on the machine. Instructions serve to follow the progress: 3.34 on `4af8d7a`, 2.94 on `0473b62`, 2.88 on `334b1d7`, all on 23 December, 2.85 on `f033321`. Each program starts just after a full garbage collection, which is not counted, in both interpreters: the collections counted are those that its own allocations cause. By kind of program, against CPython (mean, then the least and the greatest):

| Kind of program | Time | Instructions |
| --- | --- | --- |
| Sorting, very large integers | 0.39 (0.19 to 0.57) | 0.41 (0.15 to 0.82) |
| Regular expressions, `textwrap` | 1.2 (0.19 to 5.7) | 1.1 (0.19 to 5.9) |
| Compiling and `exec`, creating classes, splitting, joining and replacing text, slices, large bytes and integers, named tuples | 1.4 (0.72 to 2.5) | 1.2 (0.85 to 1.7) |
| Sets, counters, dicts, `groupby`, `lru_cache`, sorting with a key, garbage collection | 1.7 (0.31 to 5.8) | 1.9 (0.55 to 3.9) |
| `%` formatting, f-strings, `str.format`, `json.dumps`, base64, SHA-256, encodings, random numbers | 3.8 (2.1 to 7.2) | 2.7 (1.6 to 3.9) |
| Reading text files, `csv`, `json.loads`, `datetime`, `struct`, `pickle` | 4.5 (2.3 to 7.2) | 3.4 (2.0 to 4.9) |
| Small loops in Python: matrices, queens, `shuffle`, `heapq` | 5.0 (4.7 to 5.3) | 3.9 (3.6 to 4.4) |
| Modules in pure Python: `ast`, `tokenize`, `inspect`, `dataclasses`, `enum`, `difflib`, `copy`, `json` with `indent`, `pickle` | 5.6 (3.1 to 9.4) | 4.1 (1.9 to 6.8) |
| `itertools.chain` and `product` | 6.0 (4.9 to 7.3) | 4.6 (3.9 to 5.3) |
| `decimal` | 9.0 | 6.0 |
| Generators and coroutines, for each value (7 programs that are not among the 64) | | 4.8 (1.7 to 8.5) |
| The first garbage collection with `asyncio`, `unittest` and `json` loaded | 5.5: 26 ms against 4.6 | |
| One more collection when nothing has changed | 0.61: 0.98 ms against 1.6 | |
| A second interpreter that imports `asyncio`, made and ended | 2.4: 96 ms against 41 | |
| Calls between Python and C: `a + a` with two small numpy arrays | 5.5: 2.2 µs against 0.40 | |
| An instance of a Python class based on a class in C (`greenlet`) | 19.9: 2.3 µs against 0.12 | |
| `a + a` with a million elements, where the work is in C | 0.94: 0.59 ms against 0.63 | |

| Memory at most | Against CPython |
| --- | --- |
| An empty program | 4.4: 47 MB against 10.7 |
| Small objects: trees, tuples, numbers, a dict | 3.9: 54 MB against 13.9 |
| Objects of many sizes, made and dropped in disorder | 2.4: 156 MB against 66 |
| Objects of several threads | 3.9: 93 MB against 24 |

- **Start**: 14 ms against 10 for an empty program (1.7 times the instructions), 112 against 54 with `asyncio`, `unittest` and `json` imported.
- **Installation**, in seconds: `python -m venv` 1.4 against 1.6; `pip install --no-binary :all: markupsafe`, which builds `setuptools` too, 6.9 against 2.6; the same again, with the wheel that `pip` kept, 0.98 against 0.39.
- **Passwords**, in milliseconds: PBKDF2 with SHA-256, 87,000 rounds, 18.1 against 11.1; `scrypt` with n = 16,384, 35 against 29. With OpenSSL in both.
