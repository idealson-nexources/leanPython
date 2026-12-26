# The 122 tests that are skipped with LeanPython only (b25a4ef)

One is a fault. The others were run by hand where that is possible: they pass.

| tests | reason given | file | right here? |
|---|---|---|---|
| 1 | Out of type version tags | test_type_cache | **no**: `type_get_version(C)` is 0 after a lookup of an attribute in the class (`C.x`), CPython gives the class a number then |
| 57 | works on source builds only | test_gdb | yes: `python-gdb.py` reads the structures of CPython in memory |
| 25 + 4 | gui, Windows, memory | test_idle, test_tcl | CPython was built without tkinter here and ran none. With a display (`xvfb-run`) and `-u all`: 623 tests of test_idle and 48 of test_tcl run, 4 skipped in each, none fails |
| 9 | need pymalloc | test_capi.test_mem | yes: there is no pymalloc, `WITH_PYMALLOC` is 0 |
| 8 | perf trampoline | test_perf_profiler | yes: in the README |
| 7 | (none: the tests are not there) | test_capi.test_misc | yes: `test_bswap`, `test_popcount`, `test_hashtable`…: C functions of CPython's inside, tested in C; `_testinternalcapi` is a module of our own |
| 4 | "slow" conversion took only 0.01 s | test_int | yes: int to str and back are quicker than the 1/64 s that the test wants. By hand with 300,000 to 1,250,000 digits: refused with ValueError in less than 0.001 s |
| 2 | 5960 MiB of free disk space | test_largefile | the machine: with more space both pass |
| 2 | zlib is a builtin module | test_zipimport | yes: the test says itself that its fault cannot be there then |
| 1 | unicodedata is not an external module | test_inspect | yes: it is in the binary |
| 1 | landmark `Modules` is missing | test_support | yes: `srcdir` is not a folder of sources here |
| 1 | no `_xxtestfuzz` | test_xxtestfuzz | our script did not compile the module; it does now, and the test passes |
