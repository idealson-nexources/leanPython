| program | LeanPython (M instructions) | CPython | ratio | ms | CPython | ratio |
|---|---|---|---|---|---|---|
| ast.walk | 262.96 | 38.26 | 6.9 | 57.4 | 3.76 | 15.3 |
| decimal | 14.34 | 2.39 | 6.0 | 2.95 | 0.185 | 15.9 |
| re.compile | 2.68 | 0.46 | 5.9 | 0.761 | 0.0751 | 10.1 |
| deepcopy | 25.92 | 4.62 | 5.6 | 5.23 | 0.403 | 13.0 |
| pickle._loads | 24.58 | 4.41 | 5.6 | 5.08 | 0.641 | 7.9 |
| json.indent | 33.80 | 6.07 | 5.6 | 4.38 | 0.643 | 6.8 |
| pickle._dumps | 33.37 | 6.06 | 5.5 | 5.43 | 0.944 | 5.8 |
| product | 23.06 | 4.37 | 5.3 | 3.55 | 0.274 | 12.9 |
| open.iter | 15.93 | 3.23 | 4.9 | 3 | 0.337 | 8.9 |
| inspect | 0.87 | 0.19 | 4.7 | 0.189 | 0.0304 | 6.2 |
| heapq | 40.40 | 8.95 | 4.5 | 4.96 | 0.846 | 5.9 |
| ast.unparse | 295.73 | 66.54 | 4.4 | 66.9 | 8.07 | 8.3 |
| json.loads | 18.40 | 4.26 | 4.3 | 2.33 | 0.303 | 7.7 |
| ast.dump | 263.51 | 61.47 | 4.3 | 48 | 10.8 | 4.4 |
| shuffle | 20.16 | 4.79 | 4.2 | 2.64 | 0.375 | 7.0 |
| csv | 24.10 | 5.82 | 4.1 | 4.31 | 0.755 | 5.7 |
| readlines | 7.31 | 1.82 | 4.0 | 1.38 | 0.262 | 5.3 |
| format | 28.64 | 7.23 | 4.0 | 5.21 | 1.06 | 4.9 |
| nqueens | 7.20 | 1.82 | 3.9 | 1.55 | 0.295 | 5.3 |
| chain | 5.30 | 1.36 | 3.9 | 0.744 | 0.0972 | 7.6 |
| lru | 32.15 | 8.33 | 3.9 | 6.36 | 0.72 | 8.8 |
| datetime | 22.34 | 5.90 | 3.8 | 4.68 | 0.892 | 5.2 |
| matmul | 87.31 | 24.33 | 3.6 | 14.2 | 1.82 | 7.8 |
| strftime | 30.69 | 8.84 | 3.5 | 5.43 | 1.46 | 3.7 |
| sha256 | 57.92 | 16.84 | 3.4 | 6.04 | 0.482 | 12.5 |
| lines | 5.21 | 1.54 | 3.4 | 0.884 | 0.218 | 4.0 |
| enum | 1.23 | 0.37 | 3.3 | 0.191 | 0.0683 | 2.8 |
| set | 21.33 | 6.59 | 3.2 | 1.85 | 0.614 | 3.0 |
| random | 13.21 | 4.20 | 3.1 | 1.37 | 0.457 | 3.0 |
| tokenize | 169.61 | 57.69 | 2.9 | 37.9 | 9.62 | 3.9 |
| fstring | 32.68 | 11.31 | 2.9 | 6.19 | 1.83 | 3.4 |
| json.dumps | 14.37 | 5.06 | 2.8 | 2.65 | 0.356 | 7.4 |
| base64 | 3.88 | 1.40 | 2.8 | 0.455 | 0.135 | 3.4 |
| struct | 6.25 | 2.34 | 2.7 | 0.645 | 0.15 | 4.3 |
| counter | 66.66 | 25.15 | 2.6 | 7.71 | 2.95 | 2.6 |
| pickle.dumps | 5.27 | 2.06 | 2.6 | 0.807 | 0.251 | 3.2 |
| textwrap | 69.69 | 27.67 | 2.5 | 9.83 | 2.59 | 3.8 |
| groupby | 11.60 | 4.62 | 2.5 | 1.99 | 0.746 | 2.7 |
| encode | 1.07 | 0.44 | 2.4 | 0.119 | 0.0473 | 2.5 |
| difflib | 6.35 | 2.68 | 2.4 | 1.21 | 0.292 | 4.2 |
| dictiter | 4.34 | 1.85 | 2.3 | 0.694 | 0.15 | 4.6 |
| percent | 16.67 | 8.43 | 2.0 | 2.98 | 1.31 | 2.3 |
| pickle.loads | 4.99 | 2.55 | 2.0 | 0.811 | 0.335 | 2.4 |
| dataclass | 2.91 | 1.53 | 1.9 | 1.01 | 0.375 | 2.7 |
| slice | 9.93 | 5.76 | 1.7 | 1.82 | 0.91 | 2.0 |
| str+= | 8.06 | 4.83 | 1.7 | 1.27 | 0.59 | 2.1 |
| sort.key | 9.80 | 6.29 | 1.6 | 1.3 | 0.886 | 1.5 |
| bytes | 0.47 | 0.33 | 1.4 | 0.0574 | 0.0315 | 1.8 |
| namedtuple | 0.41 | 0.29 | 1.4 | 0.0845 | 0.0491 | 1.7 |
| replace | 1.32 | 1.02 | 1.3 | 0.122 | 0.183 | 0.7 |
| split.join | 3.82 | 3.06 | 1.2 | 0.547 | 0.526 | 1.0 |
| ast.parse | 60.72 | 49.82 | 1.2 | 15.2 | 9.6 | 1.6 |
| compile | 50.38 | 43.65 | 1.2 | 9.12 | 6.71 | 1.4 |
| listdel | 38.64 | 33.78 | 1.1 | 1.32 | 0.54 | 2.5 |
| int(str) | 0.97 | 0.91 | 1.1 | 0.132 | 0.101 | 1.3 |
| gc.small | 8.38 | 8.17 | 1.0 | 1.55 | 3.07 | 0.5 |
| exec | 0.18 | 0.19 | 0.9 | 0.0344 | 0.0252 | 1.4 |
| gc.collect | 30.09 | 36.07 | 0.8 | 2.59 | 8.73 | 0.3 |
| str(bigint) | 1.18 | 1.46 | 0.8 | 0.176 | 0.249 | 0.7 |
| class | 0.04 | 0.05 | 0.7 | 0.00332 | 0.00729 | 0.5 |
| sort | 6.54 | 11.98 | 0.5 | 2.18 | 3.61 | 0.6 |
| re.sub | 29.61 | 55.88 | 0.5 | 3.17 | 3.98 | 0.8 |
| re.findall | 1.60 | 8.33 | 0.2 | 0.184 | 0.685 | 0.3 |
| bigint | 0.25 | 1.65 | 0.2 | 0.0474 | 0.157 | 0.3 |

| generators, instructions a value | LeanPython | CPython | ratio |
|---|---|---|---|
| a loop over a generator | 1926 | 386 | 5.0 |
| a generator that waits inside `with` | 1929 | 392 | 4.9 |
| `send` | 5278 | 620 | 8.5 |
| `yield from`, three deep | 5362 | 800 | 6.7 |
| a generator expression | 1784 | 453 | 3.9 |
| making a generator and its first value | 5255 | 3148 | 1.7 |
| `await` of a coroutine | 6803 | 1121 | 6.1 |

| allocator, medians (least to greatest) | processor s | real s | MB |
|---|---|---|---|
| start, cpy | 0.00 (0.00 to 0.00) | 0.00 (0.00 to 0.00) | 10.76 (10.71 to 10.79) |
| start, ours | 0.00 (0.00 to 0.00) | 0.00 (0.00 to 0.00) | 47.06 (46.94 to 47.24) |
| churn, cpy | 1.81 (1.38 to 2.39) | 1.84 (1.38 to 2.39) | 66.34 (66.22 to 66.43) |
| churn, ours, slow mode | 4.53 (3.75 to 6.11) | 4.54 (3.76 to 6.12) | 154.88 (150.14 to 155.50) |
| churn, ours | 3.86 (3.57 to 5.46) | 3.87 (3.58 to 5.48) | 155.11 (154.58 to 155.49) |
| small, cpy | 0.29 (0.18 to 0.32) | 0.29 (0.18 to 0.32) | 14.01 (13.96 to 14.08) |
| small, ours, slow mode | 0.69 (0.61 to 1.02) | 0.69 (0.62 to 1.02) | 53.20 (51.11 to 53.66) |
| small, ours | 0.79 (0.58 to 1.00) | 0.79 (0.58 to 1.01) | 53.32 (52.98 to 53.59) |
| threads, cpy | 0.39 (0.39 to 0.45) | 0.39 (0.39 to 0.44) | 24.39 (19.27 to 34.88) |
| threads, ours, slow mode | 1.36 (1.24 to 1.40) | 1.37 (1.26 to 1.42) | 96.43 (87.44 to 98.03) |
| threads, ours | 1.38 (1.23 to 1.41) | 1.39 (1.24 to 1.42) | 94.00 (87.04 to 95.67) |

| leanSpec | processor s | real s | |
|---|---|---|---|
| types, replacements, ours | 1.0 | 1.0 | ==== 722 passed in 0.80s ==== |
| replacements, ours | 68.5 | 68.8 | ==== 11 passed in 68.61s ==== |
| no numba, ours | 156.7 | 156.8 | 11 passed, 1 warning in 152.72s (0:02:32) |
| no numba, cpy | 12.1 | 11.7 | 11 passed, 1 warning in 10.76s |
| numba, first, ours | | | failed: ynfunc, numba._devicearray, numba._dispatcher, numba.core.runtime._nrt_python, numba.np.ufunc._internal, numba.experimental.jitclass._box, _cffi_backend, cryptography.hazmat.bindings._rust (total: 24) |
| numba, first, ours | | | failed: ynfunc, numba._devicearray, numba._dispatcher, numba.core.runtime._nrt_python, numba.np.ufunc._internal, numba.experimental.jitclass._box, _cffi_backend, cryptography.hazmat.bindings._rust (total: 24) |
| numba, first, ours | | | failed: ynfunc, numba._devicearray, numba._dispatcher, numba.core.runtime._nrt_python, numba.np.ufunc._internal, numba.experimental.jitclass._box, _cffi_backend, cryptography.hazmat.bindings._rust (total: 24) |
| numba, first, cpy | 10.0 | 10.4 | 11 passed, 1 warning in 8.48s |
| numba, first, cpy | 9.1 | 8.7 | 11 passed, 1 warning in 7.27s |
| numba, first, cpy | 10.4 | 10.0 | 11 passed, 1 warning in 8.06s |
| numba, again, ours | | | failed: ynfunc, numba._devicearray, numba._dispatcher, numba.core.runtime._nrt_python, numba.np.ufunc._internal, numba.experimental.jitclass._box, _cffi_backend, cryptography.hazmat.bindings._rust (total: 24) |
| numba, again, ours | | | failed: ynfunc, numba._devicearray, numba._dispatcher, numba.core.runtime._nrt_python, numba.np.ufunc._internal, numba.experimental.jitclass._box, _cffi_backend, cryptography.hazmat.bindings._rust (total: 24) |
| numba, again, ours | | | failed: ynfunc, numba._devicearray, numba._dispatcher, numba.core.runtime._nrt_python, numba.np.ufunc._internal, numba.experimental.jitclass._box, _cffi_backend, cryptography.hazmat.bindings._rust (total: 24) |
| numba, again, cpy | 3.7 | 3.5 | 11 passed, 1 warning in 2.03s |
| numba, again, cpy | 4.1 | 3.7 | 11 passed, 1 warning in 1.97s |
| numba, again, cpy | 4.5 | 4.2 | 11 passed, 1 warning in 2.62s |
| types, ours | 11.0 | 10.6 | 722 passed, 1 warning in 4.59s |
| types, ours | 10.8 | 10.4 | 722 passed, 1 warning in 4.58s |
| types, ours | 10.4 | 10.1 | 722 passed, 1 warning in 4.37s |
| types, cpy | 2.7 | 2.3 | 722 passed, 1 warning in 0.79s |
| types, cpy | 2.9 | 2.5 | 722 passed, 1 warning in 0.86s |
| types, cpy | 2.8 | 2.4 | 722 passed, 1 warning in 0.84s |

Load of the machine before and after each step: instr 1.2, 1.2; gen 1.2, 2.0; start 2.0, 0.7; time64 0.7, 0.7; venv 0.7, 0.7; pass 0.7, 0.7; alloc 0.7, 0.7; misc 0.7, 0.7; spec 0.7, 0.8
