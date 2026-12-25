# The measure of `85c881c`, 24 December 2026

Program `086b7b287e3d…` (code frozen since `ed43d48`), built from a fresh clone; machine in `about.txt`, times in `steps.txt`. CPython's results are those of `reference/`, 3.12.16 built without options.

| Step | Result | File |
|---|---|---|
| CPython's suite, 669 parts | 621 as CPython; **99.41 %** of its 42,871 tests; no crash, no part without a result | `table.md` |
| failures here only | 134: 125 limits, 3 `PyFunction_SetVectorcall`, 3 `todo`, 3 that come from the test's conditions; none without a reason | `table.md`, `sort.md` |
| `.pyc` files beside the suite | 55 of 56 parts the same; `test_sys_settrace` `test_09` passes with them, as `known.txt` says | `pyc.txt` |
| ordinary user, 28 locales | 54 of 61 files as CPython; 11 failures, all with a reason | `user.txt` |
| locales | 21 locales, 18,772 lines, 0 differences | `locales.txt` |
| two big tests | right: 26 s against 4, 3 s against less than 1 | `big.txt` |
| the project's checks | conformance (also with `GCCHECK`), extensions, embedding (shared, static), replacements, leanSpec's scripts: pass | `rest.txt` |
| `lake test` | **failed**: `lean` crashed in `LeanPythonTest/Crypto`; not in every run | below |
| leanSpec's own suite | 2,781 pass, **40 fail**: 29 need the native prover, 11 are a fault of our `prometheus_client` | below |
| speed, against CPython 3.12.13 (PGO, LTO, BOLT) | 2.9 times the processor time, 2.34 times the instructions | `speed/` |

`rest-*.txt` are the logs of `85c881c`, before any correction.

## Faults found

1. **A collection beside other threads of Lean.** It goes through the heap of all threads and changes headers for a while. Inside `lean`, whose other threads count references to their own objects, memory was broken. Repeated collections: 53 crashes of 60 runs, against 1 of 57; beside a mere task of Lean, 9 of 30 against 0 of 30. `Crypto` as it is: 7 of 200 with `-j1`. The suite, run by the program itself, had no crash.
2. **`interpret` on a thread that did not initialize the modules** waits for ever (3 runs of 3 with `lean --run`).
   Both are corrected in `eb7f222`, checked by `lake test`, 400 runs of `Crypto`, conformance, `capi` and `replacements`; CPython's suite was not run on it.
3. **`prometheus_client`, our replacement**: `Gauge._value` is a number; in the real package it has `get()`. Not corrected here.
4. **`numba`**, known: the second call of a compiled function crashes, so leanSpec with `numba` has no time for LeanPython.

## To read the figures

- `test_enum` was run again after the pass: the copy of the suite lacked `Doc`, which it reads. The pass itself gave 99.40 %.
- "Fail in both" (26) counts `test_json`'s `test_highly_nested_objects_encoding`, too slow for the 100 s of both, right alone in both; and `test_freeze`, which wants CPython's sources: right in both once they are named (162 s against 155, `alone.txt`).
- The two slowest tests, alone, one run each, against the optimized CPython: `test_sumprod_stress` 134.5 s against 20.2, `test_highly_nested_objects_encoding` 201.1 against 25.1 (`alone-pgo.txt`). Ours took 123.1 and 189.9 an hour before.
- "Tests that are not there" (7): functions of `_testinternalcapi` that ours lacks, item 7 of what is left in `docs/c-api.md`.
- 4 tests of `test_int` are skipped because the conversion is too fast for what they measure.
