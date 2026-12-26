our: `cef3c27b810cf45a` built 2026-12-26 07:56; library and runner of 39d4b93 2026-12-26 07:29:27 +0000 Join claude/vitesse: the collector has its room near a limit of memory, and its own clock in the child of a fork (clean)

With a full cache: 753 files of compiled code made before the tests, by importing the 155 parts (153 without an error). The suite itself starts without any `.pyc` file.

1 functions of the C API that CPython's test modules use are missing: _Py_Get_Getpath_CodeObject

cpy: Python 3.12.16 (tags/v3.12.16:2c2462a, Dec 23 2026, 18:34:04) [GCC 13.3.0]

669 parts of 669, 635 of them as CPython. In these parts CPython runs 42871 tests, LeanPython 43189.

| tests | number |
|---|---|
| fail here only | 39 |
| without a result (crash or too slow) | 0 |
| skipped here only | 122 |
| too slow in the pass, right when run alone | 0 |
| fail in both | 25 |

As CPython: 99.62 % of its 42871 tests, the four first lines counted against us.

**Failures, by reason** (limit: in the README; cpython: its own test or installation; missing: a function of the C API; ?: to be explained)

- 15 [limit] numbers and strings compare by value with `is` (test_capi.test_unicode; test_class; test_code; test_dict; test_marshal; test_operator; test_slice; test_sys; test_unicode)
- 5 [cpython] our library is not in the directory of the tests (test_ast.test_ast; test_importlib.frozen.test_finder)
- 3 [limit] embedding: the hash seed is chosen before the library is loaded, not in `PyConfig` (test_embed)
- 3 [limit] surrogates are kept as private characters (test_unicode; test_unicodedata)
- 2 [cpython] the library of the run is not an installed one, and compiled code is kept elsewhere (test_pydoc.test_pydoc)
- 1 [limit] `Py_REFCNT` in C counts the references of C only: it is not what `sys.getrefcount` says of the class; the macro reads `ob_refcnt`, which would have to follow each copy of a reference in Lean (test_capi.test_misc)
- 1 [limit] `PyUnstable_GC_VisitObjects` does not see a list that only C holds; each list that C makes would have to be put in a chain and taken out again, at the cost of all extension modules, for a function of debugging (test_capi.test_misc)
- 1 [limit] C code that writes into a tuple that the program holds changes only what C sees; the content of a tuple is immutable here, so that another representation would be needed (test_capi.test_tuple)
- 1 [limit] `id()` of a text or a number is not an address for C (test_ctypes.test_python_api)
- 1 [limit] dicts have one form of table: `sys.getsizeof` does not change with it (test_dict)
- 1 [limit] garbage is emptied in another order than by `tp_clear` (test_gc)
- 1 [limit] the memory of an object that ended is not given at once to the next one: `id()` does not repeat (test_genexps)
- 1 [?] ValueError: lstat: embedded null character in path (test_posixpath: test_realpath_invalid_paths)
- 1 [limit] `sys.getsizeof` of a list or of the dict of an instance: what CPython has in advance depends on how the list grew and on how many instances the class had (test_sys)
- 1 [limit] no `opcode` events in a function that ran already when tracing began (test_sys_settrace)
- 1 [limit] our library is seen in the binary and not below `sys.prefix`, where CPython has it (test_sysconfig)

**Skipped here only**

- 57 unittest.case.SkipTest: test_gdb only works on source builds at the moment. (test_gdb)
- 24 Use of the 'gui' resource not enabled (test_idle)
- 9 need pymalloc (test_capi.test_mem)
- 8 unittest.case.SkipTest: perf trampoline profiling not supported (test_perf_profiler)
- 7 tests that are not there, without a reason (test_capi.test_misc)
- 2 required 5960 MiB of free disk space (test_largefile)
- 2 zlib is a builtin module (test_zipimport)
- 1 this is test for Windows system (test_idle)
- 1 unicodedata is not an external binary module (test_inspect.test_inspect)
- 1 "slow" conversion took only 0.006393741000000008 seconds. (test_int)
- 1 "slow" conversion took only 0.005515988999999999 seconds. (test_int)
- 1 "slow" conversion took only 0.011584417999999985 seconds. (test_int)
- 1 "slow" conversion took only 0.010374346000000034 seconds. (test_int)
- 1 cannot access Python source code directory: '/usr/src/python3.12/Modules' landmark is missing (test_support)
- 1 not enough memory: 4.0G minimum needed (test_tcl)
- 1 not enough memory: 12.0G minimum needed (test_tcl)
- 1 not enough memory: 10.0G minimum needed (test_tcl)
- 1 Requires Windows (test_tcl)
- 1 Out of type version tags (test_type_cache)
- 1 unittest.case.SkipTest: No module named '_xxtestfuzz' (test_xxtestfuzz)

| file | LeanPython (run / failed / skipped / s) | CPython | what differs |
|---|---|---|---|
| test_ast.test_ast | 165 / 2 / 0 / 3 | 165 / 0 / 0 / 4 | 1 fail: our library is not in the directory of the tests |
| test_capi.test_mem | 36 / 0 / 18 / 1 | 36 / 0 / 9 / 1 | 9 skipped only here: need pymalloc |
| test_capi.test_misc | 167 / 2 / 2 / 34 | 174 / 0 / 2 / 18 | 1 fail: `Py_REFCNT` in C counts the references of C only: it is not what `sys.getrefcount` says of the class; the macro reads `ob_refcnt`, which would have to follow each copy of a reference in Lean; 1 fail: `PyUnstable_GC_VisitObjects` does not see a list that only C holds; each list that C makes would have to be put in a chain and taken out again, at the cost of all extension modules, for a function of debugging; 7 tests fewer than CPython |
| test_capi.test_tuple | 12 / 1 / 0 / 0 | 12 / 0 / 0 / 0 | 1 fail: C code that writes into a tuple that the program holds changes only what C sees; the content of a tuple is immutable here, so that another representation would be needed |
| test_capi.test_unicode | 47 / 1 / 0 / 0 | 47 / 0 / 0 / 0 | 1 fail: numbers and strings compare by value with `is` |
| test_class | 20 / 1 / 0 / 0 | 20 / 0 / 0 / 0 | 1 fail: numbers and strings compare by value with `is` |
| test_code | 34 / 1 / 0 / 0 | 34 / 0 / 0 / 0 | 1 fail: numbers and strings compare by value with `is` |
| test_ctypes.test_python_api | 6 / 1 / 0 / 0 | 6 / 0 / 0 / 0 | 1 fail: `id()` of a text or a number is not an address for C |
| test_dict | 112 / 17 / 0 / 0 | 112 / 0 / 0 / 2 | 1 fail: dicts have one form of table: `sys.getsizeof` does not change with it; 1 fail: numbers and strings compare by value with `is` |
| test_embed | 71 / 3 / 4 / 4 | 71 / 0 / 4 / 12 | 3 fail: embedding: the hash seed is chosen before the library is loaded, not in `PyConfig` |
| test_gc | 47 / 1 / 1 / 2 | 47 / 0 / 1 / 6 | 1 fail: garbage is emptied in another order than by `tp_clear` |
| test_gdb | 0 / 0 / 0 / 0 | 57 / 0 / 28 / 77 | skipped as a whole: unittest.case.SkipTest: test_gdb only works on source builds at the moment. |
| test_genexps | 1 / 1 / 0 / 0 | 1 / 0 / 0 / 0 | 1 fail: the memory of an object that ended is not given at once to the next one: `id()` does not repeat |
| test_idle | 296 / 0 / 81 / 1 | 0 / 0 / 0 / 0 | 24 skipped only here: Use of the 'gui' resource not enabled; 1 skipped only here: this is test for Windows system |
| test_importlib.frozen.test_finder | 12 / 20 / 0 / 0 | 12 / 0 / 0 / 0 | 4 fail: our library is not in the directory of the tests |
| test_inspect.test_inspect | 305 / 0 / 1 / 1 | 305 / 0 / 0 / 1 | 1 skipped only here: unicodedata is not an external binary module |
| test_int | 45 / 0 / 4 / 1 | 45 / 0 / 0 / 2 | 1 skipped only here: "slow" conversion took only 0.006393741000000008 seconds.; 1 skipped only here: "slow" conversion took only 0.005515988999999999 seconds.; 1 skipped only here: "slow" conversion took only 0.011584417999999985 seconds.; 1 skipped only here: "slow" conversion took only 0.010374346000000034 seconds. |
| test_largefile | 16 / 0 / 6 / 0 | 16 / 0 / 4 / 17 | 2 skipped only here: required 5960 MiB of free disk space |
| test_marshal | 64 / 4 / 7 / 1 | 64 / 0 / 7 / 1 | 4 fail: numbers and strings compare by value with `is` |
| test_operator | 100 / 4 / 0 / 0 | 100 / 0 / 0 / 0 | 4 fail: numbers and strings compare by value with `is` |
| test_perf_profiler | 0 / 0 / 0 / 0 | 8 / 0 / 2 / 0 | skipped as a whole: unittest.case.SkipTest: perf trampoline profiling not supported |
| test_posixpath | 87 / 1 / 2 / 2 | 87 / 0 / 2 / 1 | 1 fail: ValueError: lstat: embedded null character in path (test_realpath_invalid_paths) |
| test_pydoc.test_pydoc | 97 / 2 / 3 / 4 | 97 / 0 / 3 / 5 | 2 fail: the library of the run is not an installed one, and compiled code is kept elsewhere |
| test_slice | 11 / 1 / 0 / 0 | 11 / 0 / 0 / 0 | 1 fail: numbers and strings compare by value with `is` |
| test_support | 49 / 0 / 2 / 4 | 49 / 0 / 1 / 5 | 1 skipped only here: cannot access Python source code directory: '/usr/src/python3.12/Modules' landmark is missing |
| test_sys | 74 / 2 / 6 / 5 | 74 / 0 / 6 / 2 | 1 fail: numbers and strings compare by value with `is`; 1 fail: `sys.getsizeof` of a list or of the dict of an instance: what CPython has in advance depends on how the list grew and on how many instances the class had |
| test_sys_settrace | 443 / 1 / 0 / 2 | 443 / 0 / 0 / 3 | 1 fail: no `opcode` events in a function that ran already when tracing began |
| test_sysconfig | 28 / 1 / 2 / 1 | 28 / 0 / 2 / 1 | 1 fail: our library is seen in the binary and not below `sys.prefix`, where CPython has it |
| test_tcl | 48 / 0 / 4 / 0 | 0 / 0 / 0 / 0 | 1 skipped only here: not enough memory: 4.0G minimum needed; 1 skipped only here: not enough memory: 12.0G minimum needed; 1 skipped only here: not enough memory: 10.0G minimum needed; 1 skipped only here: Requires Windows |
| test_type_cache | 7 / 0 / 1 / 0 | 7 / 0 / 0 / 0 | 1 skipped only here: Out of type version tags |
| test_unicode | 135 / 2 / 6 / 8 | 135 / 0 / 6 / 7 | 1 fail: surrogates are kept as private characters; 1 fail: numbers and strings compare by value with `is` |
| test_unicodedata | 51 / 2 / 1 / 34 | 51 / 0 / 1 / 29 | 2 fail: surrogates are kept as private characters |
| test_xxtestfuzz | 0 / 0 / 0 / 0 | 1 / 0 / 0 / 0 | skipped as a whole: unittest.case.SkipTest: No module named '_xxtestfuzz' |
| test_zipimport | 73 / 0 / 2 / 0 | 73 / 0 / 0 / 1 | 2 skipped only here: zlib is a builtin module |
