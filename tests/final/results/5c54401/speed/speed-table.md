| program | LeanPython (M instructions) | CPython | ratio | ms | CPython | ratio |
|---|---|---|---|---|---|---|
| ast.walk | 261.87 | 38.23 | 6.9 | 34.6 | 3.06 | 11.3 |
| decimal | 14.33 | 2.39 | 6.0 | 1.64 | 0.172 | 9.5 |
| re.compile | 2.68 | 0.46 | 5.9 | 0.382 | 0.0646 | 5.9 |
| deepcopy | 26.13 | 4.63 | 5.6 | 3.12 | 0.383 | 8.2 |
| json.indent | 33.84 | 6.07 | 5.6 | 4.03 | 0.505 | 8.0 |
| pickle._loads | 24.59 | 4.41 | 5.6 | 2.98 | 0.343 | 8.7 |
| pickle._dumps | 33.46 | 6.05 | 5.5 | 4.35 | 0.502 | 8.7 |
| product | 23.06 | 4.37 | 5.3 | 2.01 | 0.264 | 7.6 |
| open.iter | 15.92 | 3.23 | 4.9 | 1.73 | 0.28 | 6.2 |
| inspect | 0.87 | 0.19 | 4.7 | 0.111 | 0.0166 | 6.7 |
| ast.unparse | 298.09 | 66.54 | 4.5 | 41 | 6.97 | 5.9 |
| heapq | 39.85 | 8.95 | 4.5 | 3.77 | 0.728 | 5.2 |
| json.loads | 18.42 | 4.25 | 4.3 | 2.09 | 0.281 | 7.4 |
| ast.dump | 264.47 | 61.49 | 4.3 | 34 | 6 | 5.7 |
| shuffle | 20.16 | 4.79 | 4.2 | 1.99 | 0.347 | 5.7 |
| csv | 24.11 | 5.82 | 4.1 | 2.64 | 0.447 | 5.9 |
| readlines | 7.30 | 1.82 | 4.0 | 0.781 | 0.191 | 4.1 |
| format | 28.80 | 7.22 | 4.0 | 3.18 | 0.447 | 7.1 |
| nqueens | 7.20 | 1.82 | 3.9 | 0.961 | 0.155 | 6.2 |
| chain | 5.30 | 1.36 | 3.9 | 0.414 | 0.0819 | 5.1 |
| lru | 32.13 | 8.34 | 3.9 | 4.03 | 0.672 | 6.0 |
| datetime | 22.36 | 5.93 | 3.8 | 2.63 | 0.452 | 5.8 |
| matmul | 87.00 | 24.33 | 3.6 | 8.51 | 1.66 | 5.1 |
| strftime | 30.80 | 8.84 | 3.5 | 3.3 | 0.778 | 4.2 |
| sha256 | 57.92 | 16.84 | 3.4 | 3.41 | 0.417 | 8.2 |
| lines | 5.23 | 1.54 | 3.4 | 0.507 | 0.141 | 3.6 |
| enum | 1.23 | 0.37 | 3.3 | 0.173 | 0.0396 | 4.4 |
| set | 21.36 | 6.59 | 3.2 | 1.68 | 0.358 | 4.7 |
| random | 13.27 | 4.20 | 3.2 | 1.02 | 0.262 | 3.9 |
| tokenize | 169.85 | 57.70 | 2.9 | 22 | 5.77 | 3.8 |
| fstring | 32.82 | 11.38 | 2.9 | 3.49 | 0.958 | 3.6 |
| json.dumps | 14.37 | 4.99 | 2.9 | 1.55 | 0.336 | 4.6 |
| base64 | 3.88 | 1.40 | 2.8 | 0.332 | 0.0719 | 4.6 |
| counter | 66.63 | 25.15 | 2.6 | 5.4 | 1.49 | 3.6 |
| struct | 6.25 | 2.37 | 2.6 | 0.548 | 0.133 | 4.1 |
| pickle.dumps | 5.28 | 2.06 | 2.6 | 0.586 | 0.128 | 4.6 |
| textwrap | 69.84 | 27.68 | 2.5 | 6.51 | 2.18 | 3.0 |
| groupby | 11.61 | 4.62 | 2.5 | 1.14 | 0.699 | 1.6 |
| encode | 1.07 | 0.44 | 2.4 | 0.0845 | 0.0306 | 2.8 |
| difflib | 6.37 | 2.68 | 2.4 | 0.726 | 0.237 | 3.1 |
| dictiter | 4.31 | 1.85 | 2.3 | 0.352 | 0.0864 | 4.1 |
| percent | 16.81 | 8.51 | 2.0 | 1.66 | 0.677 | 2.5 |
| pickle.loads | 5.00 | 2.55 | 2.0 | 0.473 | 0.193 | 2.4 |
| dataclass | 2.91 | 1.53 | 1.9 | 0.836 | 0.238 | 3.5 |
| slice | 9.89 | 5.76 | 1.7 | 0.893 | 0.534 | 1.7 |
| str+= | 8.06 | 4.83 | 1.7 | 0.68 | 0.317 | 2.1 |
| sort.key | 9.80 | 6.29 | 1.6 | 1.01 | 0.827 | 1.2 |
| bytes | 0.47 | 0.33 | 1.4 | 0.0348 | 0.0213 | 1.6 |
| namedtuple | 0.41 | 0.29 | 1.4 | 0.0749 | 0.0293 | 2.6 |
| replace | 1.32 | 1.02 | 1.3 | 0.0923 | 0.122 | 0.8 |
| split.join | 3.82 | 3.06 | 1.2 | 0.466 | 0.345 | 1.3 |
| ast.parse | 60.74 | 49.84 | 1.2 | 8.45 | 5.78 | 1.5 |
| compile | 50.37 | 43.65 | 1.2 | 6.83 | 6.14 | 1.1 |
| listdel | 38.62 | 33.78 | 1.1 | 0.699 | 0.332 | 2.1 |
| int(str) | 0.97 | 0.91 | 1.1 | 0.0848 | 0.0824 | 1.0 |
| gc.small | 8.39 | 8.17 | 1.0 | 1.3 | 2.93 | 0.4 |
| exec | 0.18 | 0.19 | 1.0 | 0.023 | 0.0148 | 1.5 |
| gc.collect | 29.79 | 36.07 | 0.8 | 2.22 | 8.47 | 0.3 |
| str(bigint) | 1.19 | 1.46 | 0.8 | 0.117 | 0.207 | 0.6 |
| class | 0.04 | 0.05 | 0.7 | 0.00293 | 0.00401 | 0.7 |
| sort | 6.55 | 11.98 | 0.5 | 1.63 | 2.71 | 0.6 |
| re.sub | 29.77 | 55.88 | 0.5 | 2.42 | 3.49 | 0.7 |
| re.findall | 1.60 | 8.33 | 0.2 | 0.13 | 0.667 | 0.2 |
| bigint | 0.25 | 1.65 | 0.2 | 0.0276 | 0.137 | 0.2 |

| generators, instructions a value | LeanPython | CPython | ratio |
|---|---|---|---|
| a loop over a generator | 1930 | 386 | 5.0 |
| a generator that waits inside `with` | 1922 | 392 | 4.9 |
| `send` | 5321 | 620 | 8.6 |
| `yield from`, three deep | 5361 | 800 | 6.7 |
| a generator expression | 1782 | 453 | 3.9 |
| making a generator and its first value | 5274 | 3148 | 1.7 |
| `await` of a coroutine | 6851 | 1121 | 6.1 |

| allocator, medians (least to greatest) | processor s | real s | MB |
|---|---|---|---|
| start, cpy | 0.00 (0.00 to 0.00) | 0.00 (0.00 to 0.00) | 10.72 (10.68 to 10.77) |
| start, ours | 0.00 (0.00 to 0.00) | 0.00 (0.00 to 0.00) | 46.88 (44.97 to 47.12) |
| churn, cpy | 1.49 (1.35 to 2.08) | 1.49 (1.35 to 2.09) | 66.37 (66.27 to 66.43) |
| churn, ours, slow mode | 3.52 (3.34 to 4.14) | 3.53 (3.34 to 4.18) | 155.14 (154.62 to 155.52) |
| churn, ours | 3.48 (3.34 to 5.33) | 3.48 (3.35 to 5.33) | 155.26 (154.18 to 155.50) |
| small, cpy | 0.31 (0.16 to 0.32) | 0.31 (0.16 to 0.32) | 13.96 (13.89 to 14.03) |
| small, ours, slow mode | 0.59 (0.58 to 0.96) | 0.59 (0.58 to 0.96) | 53.27 (52.89 to 53.77) |
| small, ours | 0.61 (0.57 to 0.98) | 0.61 (0.57 to 0.98) | 52.97 (52.19 to 53.75) |
| threads, cpy | 0.35 (0.32 to 0.41) | 0.34 (0.32 to 0.40) | 24.88 (19.95 to 44.43) |
| threads, ours, slow mode | 1.19 (1.12 to 1.33) | 1.21 (1.13 to 1.33) | 93.38 (82.81 to 97.82) |
| threads, ours | 1.24 (1.17 to 1.32) | 1.26 (1.18 to 1.34) | 95.18 (86.93 to 100.77) |

| leanSpec | processor s | real s | |
|---|---|---|---|
| types, replacements, ours | 1.0 | 1.0 | ==== 722 passed in 0.75s ==== |
| replacements, ours | 56.6 | 56.7 | ==== 11 passed in 56.56s ==== |
| no numba, ours | 116.7 | 116.6 | 11 passed, 1 warning in 113.03s (0:01:53) |
| no numba, cpy | 10.6 | 10.2 | 11 passed, 1 warning in 9.03s |
| numba, first, ours | | | failed: ynfunc, numba._devicearray, numba._dispatcher, numba.core.runtime._nrt_python, numba.np.ufunc._internal, numba.experimental.jitclass._box, _cffi_backend, cryptography.hazmat.bindings._rust (total: 24) |
| numba, first, ours | | | failed: ynfunc, numba._devicearray, numba._dispatcher, numba.core.runtime._nrt_python, numba.np.ufunc._internal, numba.experimental.jitclass._box, _cffi_backend, cryptography.hazmat.bindings._rust (total: 24) |
| numba, first, ours | | | failed: ynfunc, numba._devicearray, numba._dispatcher, numba.core.runtime._nrt_python, numba.np.ufunc._internal, numba.experimental.jitclass._box, _cffi_backend, cryptography.hazmat.bindings._rust (total: 24) |
| numba, first, cpy | 7.8 | 8.1 | 11 passed, 1 warning in 6.81s |
| numba, first, cpy | 7.1 | 6.8 | 11 passed, 1 warning in 5.33s |
| numba, first, cpy | 7.1 | 6.7 | 11 passed, 1 warning in 5.43s |
| numba, again, ours | | | failed: ynfunc, numba._devicearray, numba._dispatcher, numba.core.runtime._nrt_python, numba.np.ufunc._internal, numba.experimental.jitclass._box, _cffi_backend, cryptography.hazmat.bindings._rust (total: 24) |
| numba, again, ours | | | failed: ynfunc, numba._devicearray, numba._dispatcher, numba.core.runtime._nrt_python, numba.np.ufunc._internal, numba.experimental.jitclass._box, _cffi_backend, cryptography.hazmat.bindings._rust (total: 24) |
| numba, again, ours | | | failed: ynfunc, numba._devicearray, numba._dispatcher, numba.core.runtime._nrt_python, numba.np.ufunc._internal, numba.experimental.jitclass._box, _cffi_backend, cryptography.hazmat.bindings._rust (total: 24) |
| numba, again, cpy | 3.5 | 3.1 | 11 passed, 1 warning in 1.54s |
| numba, again, cpy | 3.1 | 2.7 | 11 passed, 1 warning in 1.49s |
| numba, again, cpy | 3.0 | 2.6 | 11 passed, 1 warning in 1.40s |
| types, ours | 7.6 | 7.3 | 722 passed, 1 warning in 3.09s |
| types, ours | 7.8 | 7.4 | 722 passed, 1 warning in 3.37s |
| types, ours | 8.0 | 7.6 | 722 passed, 1 warning in 3.39s |
| types, cpy | 2.8 | 2.5 | 722 passed, 1 warning in 0.86s |
| types, cpy | 2.4 | 2.0 | 722 passed, 1 warning in 0.60s |
| types, cpy | 2.0 | 1.6 | 722 passed, 1 warning in 0.53s |

Load of the machine before and after each step: instr 11.2, 1.9; gen 1.9, 2.5; start 2.5, 0.6; time64 0.6, 0.7; venv 0.7, 0.7; pass 0.7, 0.7; alloc 0.7, 0.7; spec 0.6, 0.7; misc 0.6, 0.7
