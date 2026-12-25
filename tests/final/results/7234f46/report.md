# The lot 7234f46, measured on 25 December 2026

Program: sha256 `a5e26fad05189d20…`, after `strip -s` `9cb91b21c20daca1…`; built anew, without a profile. Not the final version: it has the fault below, corrected afterwards.

- **Fault**: `test_type_aliases` ends by a segmentation fault (`regression-odd-globals.py`: once `exec` was given a mapping with `__missing__` or `__getitem__`, a `type` statement or the bound of a type parameter in the body of a class). It came with `50108e6`; `eb7f222` is right.
- CPython's suite: 669 parts of 669, 620 as CPython, 99.41 % of its 42,871 tests. Compared with `85c881c`: 666 parts the same; better: `test_getargs` test_weird_str_subclass, `test_rlcompleter` test_global_matches; worse: `test_type_aliases`.
- pyc: 55 parts of 56 the same (`test_sys_settrace` test_09, right this time in the second pass). User: 54 files of 61, 11 failures, each with a known reason. Locales: 21, 18,772 lines, 0 differences. Big: right. Limits: one line was missing in the README.
- This repository: conformance 114/114, also with `LEANPYTHON_GCCHECK=1`; capi, embed shared and static, replacements (0 wrong), leanSpec 19/19, imports 105 and 15 expected failures; `lake test` whole. leanSpec's own suite: 2,792 pass, 29 fail as expected (11 fewer).
- Alone: the two tests of `test_hashlib` above 4 GB right; `test_threading` 20 times of 20; Crypto of `lake test` 100 of 100, Hosted 20 of 20.
- Speed against CPython 3.12.13 (PGO, LTO, BOLT): 2.32 times the instructions, 3.1 times the processor time. The machine was about a third slower than for `85c881c` (CPython too: 1.34), whose ratio was 2.9; side by side (`tests/speed/profile/pairs.py`, 3 rounds) the lot takes 0.986 of the time of `85c881c`, the control 0.989: no difference.
- Instructions against `85c881c`: 0.987. More than 3 % apart, all better: `datetime` 0.836, `decimal` 0.860, `strftime` 0.929, `bytes` 0.945, `pickle._dumps` 0.961, `nqueens` 0.961, `pickle._loads` 0.962, `heapq` 0.966. In time alone (8 rounds): `str+=` 1.08 and `slice` 1.06, for 1.00 and 1.02 of the instructions; cause not looked for.
