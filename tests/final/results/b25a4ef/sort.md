669 parts of 669; compared with 669 of /home/user/leanPython/.lake/final/rehearsal

## 1. To be explained: 1

- test.test_posixpath.PosixPathTest.test_realpath_invalid_paths
    NEW
    ValueError: lstat: embedded null character in path
    /home/user/leanPython/.lake/final/measure-b25a4ef/our/test_posixpath.txt

## 2. Under a known reason, but not in the rehearsal: 1

- test.test_sysconfig.TestSysConfig.test_user_similar
    limit: our library is seen in the binary and not below `sys.prefix`, where CPython has it
    AssertionError: '/root/.local/lib/python3.12' != '/home/user/v-b25a4ef/PythonLib/cpython'

## 3. Without a result: 0; skipped here only, new: 6

- test_int: 1 skipped: "slow" conversion took only 0.011708352000000033 seconds.
    NEW
    test.test_int.IntStrDigitLimitsTests.test_denial_of_service_prevented_int_to_str
- test_int: 1 skipped: "slow" conversion took only 0.010572309999999974 seconds.
    NEW
    test.test_int.IntStrDigitLimitsTests.test_denial_of_service_prevented_str_to_int
- test_int: 1 skipped: "slow" conversion took only 0.012094493000000095 seconds.
    NEW
    test.test_int.IntSubclassStrDigitLimitsTests.test_denial_of_service_prevented_int_to_str
- test_int: 1 skipped: "slow" conversion took only 0.010292721999999976 seconds.
    NEW
    test.test_int.IntSubclassStrDigitLimitsTests.test_denial_of_service_prevented_str_to_int
- test_largefile: 2 skipped: required 5960 MiB of free disk space
    NEW
    test.test_largefile.TestCopyfile.test_it, test.test_largefile.TestSocketSendfile.test_it
- test_perf_profiler: 8 skipped, expected: limit in the README: `perf` cannot show Python functions; skipped as on a platform without that support (failed in the rehearsal)

## 4. Reasons that nothing used

- limit: numbers and strings compare by value with `is`
    test_dict\.DictTest\.test_str_nonstr
    failed in test_dict in the rehearsal, not now
- limit: numbers and strings compare by value with `is`
    test_marshal\.(InstancingTestCase\.test(Int|Str|Float|Bytes)|InterningTestCase\.testNoIntern)
    failed in test_marshal in the rehearsal, not now
- limit: numbers and strings compare by value with `is`
    test_code\.\S*test_interned_string_with_null
    failed in test_code in the rehearsal, not now
- limit: numbers and strings compare by value with `is`
    test_class\.\S*testSetattrWrapperNameIntern
    failed in test_class in the rehearsal, not now
- limit: numbers and strings compare by value with `is`
    test_operator\.\S*test_is(_not)?$
    failed in test_operator in the rehearsal, not now
- limit: numbers and strings compare by value with `is`
    test_slice\.\S*test_pickle$
    failed in test_slice in the rehearsal, not now
- limit: numbers and strings compare by value with `is`
    test_unicode\.\S*test_getnewargs
    failed in test_unicode in the rehearsal, not now
- limit: numbers and strings compare by value with `is`
    test_capi\.test_unicode\.\S*test_fromobject
    failed in test_capi.test_unicode in the rehearsal, not now
- limit: macOS: the runtime of Lean opens descriptors of its own before the program
    test_subprocess\.\S*test_pass_fds_redirected
    failed in test_subprocess in the rehearsal, not now
- cpython: the suite of the run is reached through a symbolic link (CPython fails too)
    test_unittest\.\S*testSelectedTestNamesFunctionalTest
    not in the rehearsal either
- limit: slower: the server of the test waits 1 ms for the client (three times of four; run without root only)
    test_httpservers\.\S*test_large_content_length_truncated
    not in the rehearsal either
- cpython: macOS: Homebrew's `_testinternalcapi` was compiled with pymalloc, which our build data says is not there
    test_cmd_line\.\S*test_(pythonmalloc|xdev)$
    not in the rehearsal either
- cpython: `sys.dont_write_bytecode` is true when the library comes from LEANPYTHON_LIB, as in the run
    test_compileall\.HardlinkDedupTests\w*\.test_import
    not in the rehearsal either
- limit: slower: generators nested 20,000 deep take 2 to 6 minutes before the `RecursionError` (CPython: 3 to 11 s)
    test_json\.\S*test_highly_nested_objects_encoding
    failed in test_json.test_recursion in the rehearsal, not now
- cpython: macOS: it wants a checkout of CPython, and the suite comes from an installed one (CPython skips it)
    test_asdl_parser\.
    not in the rehearsal either
- cpython: the variable that it reads is set by `regrtest` (CPython fails too when the file runs alone)
    test_regrtest\.\S*test_unicode_guard_env
    failed in test_regrtest in the rehearsal, not now
- limit: slower: a million objects of C, one in the other, take 16 to 20 s: the delay of a test, on a loaded machine
    test_capi\.\S*test_trashcan_python_class[12]
    not in the rehearsal either
- limit: slower: 254 s on an M1 Pro, beyond a limit of 120 s for a test
    test_math\.\S*test_sumprod_stress
    failed in test_math in the rehearsal, not now
- limit: slower: 106 s alone on an M1 Pro, beyond a limit of 120 s when others run
    test_lib2to3\.\S*test_all_project_files
    not in the rehearsal either

## 5. Failures of the rehearsal that are gone: 115

- test_ast.test_ast: 2: test_issue31592, test_singletons
- test_call: 3: test_setvectorcall, test_setvectorcall_load_attr_specialization_deopt, test_setvectorcall_load_attr_specialization_skip
- test_capi.test_getargs: 2: test_weird_str_subclass, test_weird_str_subclass2
- test_capi.test_misc: 7: test_c_subclass_of_heap_ctype_with_tpdealloc_decrefs_once, test_inlined_binary_subscr, test_inlined_call, test_inlined_call_function_ex, test_inlined_for_iter, test_inlined_load_attr, test_inlined_send
- test_capi.test_unicode: 1: test_fromobject
- test_capi.test_watchers: 34: test_allocate_too_many_watchers, test_clear_out_of_range_watcher_id, test_clear_unassigned_watcher_id, test_code_object_events_dispatched, test_dealloc_error, test_error, test_clear, test_clear_out_of_range_watcher_id…
- test_class: 1: testSetattrWrapperNameIntern
- test_cmd_line: 1: test_xoption_frozen_modules
- test_code: 1: test_interned_string_with_null
- test_ctypes.test_values: 1: test_frozentable
- test_descr: 2: test_vicious_descriptor_nonsense, test_type_lookup_mro_reference
- test_dict: 1: test_str_nonstr
- test_dict_version: 2: test_setitem_same_value, test_setitem_same_value
- test_embed: 7: test_specialized_static_code_gets_unspecialized_at_Py_FINALIZE, test_init_is_python_build_with_home, test_init_isolated_config, test_init_pybuilddir, test_init_pyvenv_cfg, test_init_setpythonhome, test_preinit_isolated_config
- test_exceptions: 2: test_memory_error_in_PyErr_PrintEx, test_recursion_normalizing_with_no_memory
- test_finalization: 2: test_legacy_resurrect, test_non_gc_resurrect
- test_frame: 1: test_sneaky_frame_object
- test_import: 2: test_isolated_config, test_python_compat
- test_int: 2: test_pylong_misbehavior_error_path_from_str, test_pylong_misbehavior_error_path_to_str
- test_marshal: 4: testFloat, testInt, testStr, testNoIntern
- test_math: 1: test_sumprod_stress
- test_operator: 4: test_is, test_is_not, test_is, test_is_not
- test_peg_generator.test_c_parser: 22: test_advanced_left_recursive, test_c_parser, test_cut, test_error_in_rules, test_forced, test_forced_with_group, test_gather, test_gather_action_ast…
- test_pickle: 2: test_pickler, test_unpickler
- test_posix: 1: test_unshare_setns
- test_pyclbr: 2: test_easy, test_others
- test_repl: 1: test_no_memory
- test_slice: 1: test_pickle
- test_subprocess: 1: test_pass_fds_redirected
- test_unicode: 1: test_getnewargs
- test_warnings: 1: test_tracemalloc
