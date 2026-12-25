our: `34fd40226701e766` built 2026-12-25 23:23; library and runner of 6f32f0c 2026-12-25 22:53:36 +0000 Journal: four lots joined (clean)

With a full cache: 243 files of compiled code made before the tests, by importing the 84 parts (82 without an error). The suite itself starts without any `.pyc` file.

1 functions of the C API that CPython's test modules use are missing: _Py_Get_Getpath_CodeObject

cpy: Python 3.12.16 (tags/v3.12.16:2c2462a, Dec 23 2026, 18:34:04) [GCC 13.3.0]

669 parts of 669, 628 of them as CPython. In these parts CPython runs 42871 tests, LeanPython 43189.

| tests | number |
|---|---|
| fail here only | 53 |
| without a result (crash or too slow) | 0 |
| skipped here only | 120 |
| too slow in the pass, right when run alone | 0 |
| fail in both | 25 |

As CPython: 99.60 % of its 42871 tests, the four first lines counted against us.

**Failures, by reason** (limit: in the README; cpython: its own test or installation; missing: a function of the C API; ?: to be explained)

- 15 [limit] numbers and strings compare by value with `is` (test_capi.test_unicode; test_class; test_code; test_dict; test_marshal; test_operator; test_slice; test_sys; test_unicode)
- 6 [limit] modules of the library are never frozen (test_cmd_line; test_ctypes.test_values; test_importlib.frozen.test_finder)
- 3 [limit] embedding: the hash seed is chosen before the library is loaded, not in `PyConfig` (test_embed)
- 3 [limit] an allocator made to fail does not reach the memory of Lean's values (test_exceptions; test_repl)
- 3 [limit] surrogates are kept as private characters (test_unicode; test_unicodedata)
- 2 [limit] `ma_version_tag` changes too when the value written is the same one (test_dict_version)
- 2 [limit] the loader of the library in the binary is not one of CPython's (test_import)
- 2 [limit] conversions of integers do not go through `_pylong` (test_int)
- 2 [limit] `sys.getsizeof` of picklers and unpicklers is that of this interpreter (test_pickle)
- 2 [cpython] the library of the run is not an installed one, and compiled code is kept elsewhere (test_pydoc.test_pydoc)
- 1 [cpython] our library is not in the directory of the tests (test_ast.test_ast)
- 1 [limit] `Py_REFCNT` in C counts the references of C only: it is not what `sys.getrefcount` says of the class (test_capi.test_misc)
- 1 [limit] `PyUnstable_GC_VisitObjects` does not see a list that only C holds (test_capi.test_misc)
- 1 [limit] C code that writes into a tuple that the program holds changes only what C sees (test_capi.test_tuple)
- 1 [limit] version tags of types are not kept as CPython keeps them (test_capi.test_watchers)
- 1 [limit] `id()` of a text or a number is not an address for C (test_ctypes.test_python_api)
- 1 [limit] dicts have one form of table: `sys.getsizeof` does not change with it (test_dict)
- 1 [limit] after `gc.set_threshold(1)` a collection does not begin at the very next object: they are counted by 1024 (test_frame)
- 1 [limit] garbage is emptied in another order than by `tp_clear` (test_gc)
- 1 [limit] the memory of an object that ended is not given at once to the next one: `id()` does not repeat (test_genexps)
- 1 [limit] the runtime opens descriptors of its own before the program (test_subprocess)
- 1 [limit] `sys.getsizeof` of classes and of what CPython rounds up is that of this interpreter (test_sys)
- 1 [limit] no `opcode` events in a function that ran already when tracing began (test_sys_settrace)

**Skipped here only**

- 57 unittest.case.SkipTest: test_gdb only works on source builds at the moment. (test_gdb)
- 24 Use of the 'gui' resource not enabled (test_idle)
- 9 need pymalloc (test_capi.test_mem)
- 8 unittest.case.SkipTest: perf trampoline profiling not supported (test_perf_profiler)
- 7 tests that are not there, without a reason (test_capi.test_misc)
- 2 zlib is a builtin module (test_zipimport)
- 1 this is test for Windows system (test_idle)
- 1 unicodedata is not an external binary module (test_inspect.test_inspect)
- 1 "slow" conversion took only 0.006237636000000046 seconds. (test_int)
- 1 "slow" conversion took only 0.005310886999999986 seconds. (test_int)
- 1 "slow" conversion took only 0.005812061999999951 seconds. (test_int)
- 1 "slow" conversion took only 0.005181011999999985 seconds. (test_int)
- 1 cannot access Python source code directory: '/usr/src/python3.12/Modules' landmark is missing (test_support)
- 1 not enough memory: 4.0G minimum needed (test_tcl)
- 1 not enough memory: 12.0G minimum needed (test_tcl)
- 1 not enough memory: 10.0G minimum needed (test_tcl)
- 1 Requires Windows (test_tcl)
- 1 Out of type version tags (test_type_cache)
- 1 unittest.case.SkipTest: No module named '_xxtestfuzz' (test_xxtestfuzz)

| file | LeanPython (run / failed / skipped / s) | CPython | what differs |
|---|---|---|---|
| test_ast.test_ast | 165 / 2 / 0 / 4 | 165 / 0 / 0 / 4 | 1 fail: our library is not in the directory of the tests |
| test_capi.test_mem | 36 / 0 / 18 / 1 | 36 / 0 / 9 / 1 | 9 skipped only here: need pymalloc |
| test_capi.test_misc | 167 / 2 / 2 / 43 | 174 / 0 / 2 / 18 | 1 fail: `Py_REFCNT` in C counts the references of C only: it is not what `sys.getrefcount` says of the class; 1 fail: `PyUnstable_GC_VisitObjects` does not see a list that only C holds; 7 tests fewer than CPython |
| test_capi.test_tuple | 12 / 1 / 0 / 0 | 12 / 0 / 0 / 0 | 1 fail: C code that writes into a tuple that the program holds changes only what C sees |
| test_capi.test_unicode | 47 / 1 / 0 / 0 | 47 / 0 / 0 / 0 | 1 fail: numbers and strings compare by value with `is` |
| test_capi.test_watchers | 51 / 1 / 0 / 1 | 51 / 0 / 0 / 0 | 1 fail: version tags of types are not kept as CPython keeps them |
| test_class | 20 / 1 / 0 / 0 | 20 / 0 / 0 / 0 | 1 fail: numbers and strings compare by value with `is` |
| test_cmd_line | 55 / 3 / 2 / 5 | 55 / 0 / 2 / 5 | 1 fail: modules of the library are never frozen |
| test_code | 34 / 1 / 0 / 1 | 34 / 0 / 0 / 0 | 1 fail: numbers and strings compare by value with `is` |
| test_ctypes.test_python_api | 6 / 1 / 0 / 0 | 6 / 0 / 0 / 0 | 1 fail: `id()` of a text or a number is not an address for C |
| test_ctypes.test_values | 5 / 1 / 0 / 0 | 5 / 0 / 0 / 0 | 1 fail: modules of the library are never frozen |
| test_dict | 112 / 17 / 0 / 1 | 112 / 0 / 0 / 2 | 1 fail: dicts have one form of table: `sys.getsizeof` does not change with it; 1 fail: numbers and strings compare by value with `is` |
| test_dict_version | 22 / 2 / 0 / 0 | 22 / 0 / 0 / 0 | 2 fail: `ma_version_tag` changes too when the value written is the same one |
| test_embed | 71 / 3 / 4 / 4 | 71 / 0 / 4 / 12 | 3 fail: embedding: the hash seed is chosen before the library is loaded, not in `PyConfig` |
| test_exceptions | 101 / 2 / 2 / 4 | 101 / 0 / 2 / 6 | 2 fail: an allocator made to fail does not reach the memory of Lean's values |
| test_frame | 20 / 1 / 0 / 0 | 20 / 0 / 0 / 0 | 1 fail: after `gc.set_threshold(1)` a collection does not begin at the very next object: they are counted by 1024 |
| test_gc | 47 / 1 / 1 / 3 | 47 / 0 / 1 / 6 | 1 fail: garbage is emptied in another order than by `tp_clear` |
| test_gdb | 0 / 0 / 0 / 0 | 57 / 0 / 28 / 77 | skipped as a whole: unittest.case.SkipTest: test_gdb only works on source builds at the moment. |
| test_genexps | 1 / 1 / 0 / 0 | 1 / 0 / 0 / 0 | 1 fail: the memory of an object that ended is not given at once to the next one: `id()` does not repeat |
| test_idle | 296 / 0 / 81 / 1 | 0 / 0 / 0 / 0 | 24 skipped only here: Use of the 'gui' resource not enabled; 1 skipped only here: this is test for Windows system |
| test_import | 104 / 2 / 3 / 3 | 104 / 0 / 3 / 5 | 2 fail: the loader of the library in the binary is not one of CPython's |
| test_importlib.frozen.test_finder | 12 / 20 / 0 / 0 | 12 / 0 / 0 / 0 | 4 fail: modules of the library are never frozen |
| test_inspect.test_inspect | 305 / 0 / 1 / 2 | 305 / 0 / 0 / 1 | 1 skipped only here: unicodedata is not an external binary module |
| test_int | 45 / 2 / 4 / 1 | 45 / 0 / 0 / 2 | 2 fail: conversions of integers do not go through `_pylong`; 1 skipped only here: "slow" conversion took only 0.006237636000000046 seconds.; 1 skipped only here: "slow" conversion took only 0.005310886999999986 seconds.; 1 skipped only here: "slow" conversion took only 0.005812061999999951 seconds.; 1 skipped only here: "slow" conversion took only 0.005181011999999985 seconds. |
| test_marshal | 64 / 4 / 7 / 1 | 64 / 0 / 7 / 1 | 4 fail: numbers and strings compare by value with `is` |
| test_operator | 100 / 4 / 0 / 0 | 100 / 0 / 0 / 0 | 4 fail: numbers and strings compare by value with `is` |
| test_perf_profiler | 0 / 0 / 0 / 0 | 8 / 0 / 2 / 0 | skipped as a whole: unittest.case.SkipTest: perf trampoline profiling not supported |
| test_pickle | 860 / 2 / 41 / 18 | 860 / 0 / 41 / 9 | 2 fail: `sys.getsizeof` of picklers and unpicklers is that of this interpreter |
| test_pydoc.test_pydoc | 97 / 2 / 3 / 6 | 97 / 0 / 3 / 5 | 2 fail: the library of the run is not an installed one, and compiled code is kept elsewhere |
| test_repl | 6 / 1 / 0 / 1 | 6 / 0 / 0 / 1 | 1 fail: an allocator made to fail does not reach the memory of Lean's values |
| test_slice | 11 / 1 / 0 / 0 | 11 / 0 / 0 / 0 | 1 fail: numbers and strings compare by value with `is` |
| test_subprocess | 341 / 1 / 38 / 27 | 341 / 0 / 40 / 30 | 1 fail: the runtime opens descriptors of its own before the program |
| test_support | 49 / 0 / 2 / 6 | 49 / 0 / 1 / 5 | 1 skipped only here: cannot access Python source code directory: '/usr/src/python3.12/Modules' landmark is missing |
| test_sys | 74 / 2 / 6 / 5 | 74 / 0 / 6 / 2 | 1 fail: numbers and strings compare by value with `is`; 1 fail: `sys.getsizeof` of classes and of what CPython rounds up is that of this interpreter |
| test_sys_settrace | 443 / 1 / 0 / 4 | 443 / 0 / 0 / 3 | 1 fail: no `opcode` events in a function that ran already when tracing began |
| test_tcl | 48 / 0 / 4 / 0 | 0 / 0 / 0 / 0 | 1 skipped only here: not enough memory: 4.0G minimum needed; 1 skipped only here: not enough memory: 12.0G minimum needed; 1 skipped only here: not enough memory: 10.0G minimum needed; 1 skipped only here: Requires Windows |
| test_type_cache | 7 / 0 / 1 / 0 | 7 / 0 / 0 / 0 | 1 skipped only here: Out of type version tags |
| test_unicode | 135 / 2 / 6 / 8 | 135 / 0 / 6 / 7 | 1 fail: surrogates are kept as private characters; 1 fail: numbers and strings compare by value with `is` |
| test_unicodedata | 51 / 2 / 1 / 37 | 51 / 0 / 1 / 29 | 2 fail: surrogates are kept as private characters |
| test_xxtestfuzz | 0 / 0 / 0 / 0 | 1 / 0 / 0 / 0 | skipped as a whole: unittest.case.SkipTest: No module named '_xxtestfuzz' |
| test_zipimport | 73 / 0 / 2 / 0 | 73 / 0 / 0 / 1 | 2 skipped only here: zlib is a builtin module |
