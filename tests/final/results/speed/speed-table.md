| program | LeanPython (M instructions) | CPython | ratio | ms | CPython | ratio |
|---|---|---|---|---|---|---|
| decimal | 16.67 | 2.39 | 7.0 | 2 | 0.183 | 10.9 |
| ast.walk | 261.47 | 38.12 | 6.9 | 35.7 | 3.22 | 11.1 |
| re.compile | 2.72 | 0.46 | 6.0 | 0.408 | 0.0665 | 6.1 |
| pickle._loads | 25.55 | 4.42 | 5.8 | 3.13 | 0.355 | 8.8 |
| pickle._dumps | 34.72 | 6.04 | 5.7 | 4.46 | 0.528 | 8.4 |
| deepcopy | 26.13 | 4.63 | 5.6 | 3.1 | 0.414 | 7.5 |
| json.indent | 33.75 | 6.11 | 5.5 | 4.14 | 0.53 | 7.8 |
| product | 23.18 | 4.37 | 5.3 | 2.11 | 0.268 | 7.9 |
| open.iter | 16.28 | 3.23 | 5.0 | 1.81 | 0.298 | 6.1 |
| inspect | 0.87 | 0.19 | 4.7 | 0.121 | 0.0172 | 7.0 |
| heapq | 41.82 | 8.95 | 4.7 | 4.19 | 0.77 | 5.4 |
| datetime | 26.71 | 5.94 | 4.5 | 3.27 | 0.502 | 6.5 |
| ast.unparse | 294.88 | 66.93 | 4.4 | 41.7 | 7.48 | 5.6 |
| json.loads | 18.42 | 4.23 | 4.4 | 2.17 | 0.291 | 7.5 |
| ast.dump | 264.60 | 61.49 | 4.3 | 35 | 6.37 | 5.5 |
| shuffle | 20.37 | 4.79 | 4.3 | 2.08 | 0.366 | 5.7 |
| csv | 24.24 | 5.82 | 4.2 | 2.68 | 0.47 | 5.7 |
| nqueens | 7.49 | 1.83 | 4.1 | 0.999 | 0.168 | 5.9 |
| readlines | 7.41 | 1.87 | 4.0 | 0.853 | 0.209 | 4.1 |
| lru | 33.04 | 8.35 | 4.0 | 4.27 | 0.684 | 6.2 |
| format | 28.62 | 7.24 | 4.0 | 3.34 | 0.481 | 6.9 |
| chain | 5.37 | 1.37 | 3.9 | 0.446 | 0.0834 | 5.3 |
| strftime | 33.03 | 8.85 | 3.7 | 3.57 | 0.81 | 4.4 |
| matmul | 88.85 | 24.34 | 3.7 | 8.84 | 2.61 | 3.4 |
| sha256 | 57.92 | 16.85 | 3.4 | 3.54 | 0.449 | 7.9 |
| lines | 5.29 | 1.54 | 3.4 | 0.528 | 0.142 | 3.7 |
| enum | 1.25 | 0.37 | 3.4 | 0.194 | 0.0504 | 3.9 |
| set | 21.35 | 6.61 | 3.2 | 1.74 | 0.393 | 4.4 |
| random | 13.22 | 4.29 | 3.1 | 2.17 | 0.268 | 8.1 |
| tokenize | 168.14 | 57.86 | 2.9 | 22.2 | 6.11 | 3.6 |
| json.dumps | 14.57 | 5.03 | 2.9 | 1.59 | 0.35 | 4.5 |
| fstring | 32.61 | 11.39 | 2.9 | 3.62 | 0.985 | 3.7 |
| base64 | 3.88 | 1.40 | 2.8 | 0.353 | 0.0793 | 4.4 |
| counter | 67.11 | 25.15 | 2.7 | 5.5 | 1.57 | 3.5 |
| struct | 6.26 | 2.35 | 2.7 | 0.546 | 0.14 | 3.9 |
| groupby | 11.80 | 4.63 | 2.5 | 1.19 | 0.736 | 1.6 |
| textwrap | 70.38 | 27.71 | 2.5 | 6.8 | 2.29 | 3.0 |
| pickle.dumps | 5.29 | 2.10 | 2.5 | 0.586 | 0.135 | 4.3 |
| encode | 1.07 | 0.44 | 2.4 | 0.0893 | 0.0313 | 2.9 |
| difflib | 6.37 | 2.70 | 2.4 | 0.751 | 0.249 | 3.0 |
| dictiter | 4.33 | 1.85 | 2.3 | 0.382 | 0.0929 | 4.1 |
| pickle.loads | 4.98 | 2.52 | 2.0 | 0.469 | 0.2 | 2.3 |
| percent | 16.66 | 8.51 | 2.0 | 1.71 | 0.716 | 2.4 |
| dataclass | 2.94 | 1.53 | 1.9 | 0.913 | 0.294 | 3.1 |
| slice | 9.76 | 5.82 | 1.7 | 0.878 | 0.499 | 1.8 |
| str+= | 8.08 | 4.93 | 1.6 | 0.681 | 0.321 | 2.1 |
| sort.key | 9.84 | 6.30 | 1.6 | 1.05 | 0.923 | 1.1 |
| bytes | 0.49 | 0.33 | 1.5 | 0.0375 | 0.0233 | 1.6 |
| namedtuple | 0.42 | 0.29 | 1.4 | 0.065 | 0.0306 | 2.1 |
| replace | 1.32 | 1.02 | 1.3 | 0.156 | 0.137 | 1.1 |
| split.join | 3.84 | 3.07 | 1.2 | 0.669 | 0.375 | 1.8 |
| ast.parse | 60.79 | 49.78 | 1.2 | 8.56 | 6.24 | 1.4 |
| compile | 50.37 | 43.72 | 1.2 | 7.25 | 6.5 | 1.1 |
| listdel | 38.74 | 33.79 | 1.1 | 0.773 | 0.345 | 2.2 |
| int(str) | 0.98 | 0.91 | 1.1 | 0.0881 | 0.084 | 1.0 |
| gc.small | 8.28 | 8.17 | 1.0 | 1.37 | 2.89 | 0.5 |
| exec | 0.18 | 0.19 | 0.9 | 0.0255 | 0.0155 | 1.6 |
| gc.collect | 29.36 | 36.07 | 0.8 | 2.77 | 8.79 | 0.3 |
| str(bigint) | 1.19 | 1.46 | 0.8 | 0.121 | 0.212 | 0.6 |
| class | 0.04 | 0.05 | 0.7 | 0.00297 | 0.00402 | 0.7 |
| sort | 6.54 | 11.98 | 0.5 | 2.24 | 2.82 | 0.8 |
| re.sub | 29.61 | 55.89 | 0.5 | 2.52 | 3.73 | 0.7 |
| re.findall | 1.60 | 8.33 | 0.2 | 0.136 | 0.689 | 0.2 |
| bigint | 0.25 | 1.65 | 0.2 | 0.0284 | 0.139 | 0.2 |

| generators, instructions a value | LeanPython | CPython | ratio |
|---|---|---|---|
| a loop over a generator | 1926 | 386 | 5.0 |
| a generator that waits inside `with` | 1929 | 392 | 4.9 |
| `send` | 5041 | 620 | 8.1 |
| `yield from`, three deep | 5362 | 800 | 6.7 |
| a generator expression | 1781 | 453 | 3.9 |
| making a generator and its first value | 5257 | 3148 | 1.7 |
| `await` of a coroutine | 6803 | 1121 | 6.1 |

| allocator, medians (least to greatest) | processor s | real s | MB |
|---|---|---|---|
| start, cpy | 0.00 (0.00 to 0.00) | 0.00 (0.00 to 0.00) | 10.74 (10.68 to 10.80) |
| start, ours | 0.00 (0.00 to 0.00) | 0.00 (0.00 to 0.00) | 47.63 (45.16 to 47.91) |
| churn, cpy | 1.55 (1.29 to 2.50) | 1.57 (1.29 to 2.51) | 66.38 (66.34 to 66.46) |
| churn, ours, slow mode | 3.70 (3.43 to 4.04) | 3.70 (3.44 to 4.04) | 155.73 (153.37 to 156.19) |
| churn, ours | 3.53 (3.47 to 4.91) | 3.54 (3.47 to 4.92) | 155.90 (153.41 to 156.00) |
| small, cpy | 0.23 (0.17 to 0.31) | 0.24 (0.17 to 0.31) | 14.07 (14.01 to 14.14) |
| small, ours, slow mode | 0.60 (0.57 to 0.99) | 0.61 (0.57 to 0.99) | 54.01 (53.70 to 54.26) |
| small, ours | 0.59 (0.56 to 0.94) | 0.59 (0.56 to 0.94) | 54.06 (51.67 to 54.22) |
| threads, cpy | 0.35 (0.30 to 0.39) | 0.35 (0.30 to 0.39) | 24.04 (19.67 to 33.53) |
| threads, ours, slow mode | 1.22 (1.09 to 1.35) | 1.22 (1.09 to 1.36) | 92.32 (86.30 to 98.23) |
| threads, ours | 1.21 (1.05 to 1.23) | 1.21 (1.05 to 1.24) | 96.31 (86.01 to 100.34) |

| leanSpec | processor s | real s | |
|---|---|---|---|
| types, replacements, ours | 1.3 | 1.3 | ==== 722 passed in 1.05s ==== |
| replacements, ours | 62.3 | 62.4 | ==== 11 passed in 62.24s ==== |
| no numba, ours | 151.0 | 150.9 | 11 passed, 1 warning in 146.85s (0:02:26) |
| no numba, cpy | 17.1 | 16.8 | 11 passed, 1 warning in 15.41s |
| numba, first, ours | | | failed: ynfunc, numba._devicearray, numba._dispatcher, numba.core.runtime._nrt_python, numba.np.ufunc._internal, numba.experimental.jitclass._box, _cffi_backend, cryptography.hazmat.bindings._rust (total: 24) |
| numba, first, ours | | | failed: ynfunc, numba._devicearray, numba._dispatcher, numba.core.runtime._nrt_python, numba.np.ufunc._internal, numba.experimental.jitclass._box, _cffi_backend, cryptography.hazmat.bindings._rust (total: 24) |
| numba, first, ours | | | failed: ynfunc, numba._devicearray, numba._dispatcher, numba.core.runtime._nrt_python, numba.np.ufunc._internal, numba.experimental.jitclass._box, _cffi_backend, cryptography.hazmat.bindings._rust (total: 24) |
| numba, first, cpy | 9.4 | 9.1 | 11 passed, 1 warning in 7.32s |
| numba, first, cpy | 9.5 | 9.1 | 11 passed, 1 warning in 7.26s |
| numba, first, cpy | 7.1 | 6.7 | 11 passed, 1 warning in 5.42s |
| numba, again, ours | | | failed: ynfunc, numba._devicearray, numba._dispatcher, numba.core.runtime._nrt_python, numba.np.ufunc._internal, numba.experimental.jitclass._box, _cffi_backend, cryptography.hazmat.bindings._rust (total: 24) |
| numba, again, ours | | | failed: ynfunc, numba._devicearray, numba._dispatcher, numba.core.runtime._nrt_python, numba.np.ufunc._internal, numba.experimental.jitclass._box, _cffi_backend, cryptography.hazmat.bindings._rust (total: 24) |
| numba, again, ours | | | failed: ynfunc, numba._devicearray, numba._dispatcher, numba.core.runtime._nrt_python, numba.np.ufunc._internal, numba.experimental.jitclass._box, _cffi_backend, cryptography.hazmat.bindings._rust (total: 24) |
| numba, again, cpy | 3.6 | 3.2 | 11 passed, 1 warning in 1.66s |
| numba, again, cpy | 3.0 | 2.6 | 11 passed, 1 warning in 1.46s |
| numba, again, cpy | 4.4 | 4.0 | 11 passed, 1 warning in 2.49s |
| types, ours | 8.3 | 7.9 | 722 passed, 1 warning in 3.07s |
| types, ours | 7.7 | 7.3 | 722 passed, 1 warning in 3.02s |
| types, ours | 7.5 | 7.1 | 722 passed, 1 warning in 3.01s |
| types, cpy | 2.1 | 1.8 | 722 passed, 1 warning in 0.65s |
| types, cpy | 2.3 | 1.9 | 722 passed, 1 warning in 0.64s |
| types, cpy | 2.2 | 1.8 | 722 passed, 1 warning in 0.56s |

Load of the machine before and after each step: instr 0.8, 1.2; gen 1.2, 2.0; start 2.0, 0.6; time64 0.6, 0.8; venv 0.8, 0.8; pass 0.8, 0.7; alloc 0.7, 0.5; misc 0.5, 0.6; spec 0.7, 0.7
