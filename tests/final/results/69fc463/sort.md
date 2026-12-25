669 parts of 669; compared with 669 of /home/user/leanPython/.lake/final/rehearsal

## 1. To be explained: 0


## 2. Under a known reason, but not in the rehearsal: 2

- test.test_capi.test_misc.CAPITest.test_subclass_of_heap_gc_ctype_with_del_modifying_dunder_class_only_decrefs_once
    limit: an instance made by C of a subclass of a heap type counts its class twice
    AssertionError: 7 != 6
- test.test_capi.test_misc.CAPITest.test_subclass_of_heap_gc_ctype_with_tpdealloc_decrefs_once
    limit: an instance made by C of a subclass of a heap type counts its class twice
    AssertionError: 9 != 8

## 3. Without a result: 0; skipped here only, new: 4

- test_int: 1 skipped: "slow" conversion took only 0.006791426999999961 seconds.
    NEW
    test.test_int.IntStrDigitLimitsTests.test_denial_of_service_prevented_int_to_str
- test_int: 1 skipped: "slow" conversion took only 0.005861455999999987 seconds.
    NEW
    test.test_int.IntStrDigitLimitsTests.test_denial_of_service_prevented_str_to_int
- test_int: 1 skipped: "slow" conversion took only 0.012265575000000029 seconds.
    NEW
    test.test_int.IntSubclassStrDigitLimitsTests.test_denial_of_service_prevented_int_to_str
- test_int: 1 skipped: "slow" conversion took only 0.010517149999999975 seconds.
    NEW
    test.test_int.IntSubclassStrDigitLimitsTests.test_denial_of_service_prevented_str_to_int
- test_perf_profiler: 8 skipped, expected: limit in the README: `perf` cannot show Python functions; skipped as on a platform without that support (failed in the rehearsal)

## 4. Reasons that nothing used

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

## 5. Failures of the rehearsal that are gone: 40

- test_capi.test_getargs: 2: test_weird_str_subclass, test_weird_str_subclass2
- test_capi.test_watchers: 33: test_allocate_too_many_watchers, test_clear_out_of_range_watcher_id, test_clear_unassigned_watcher_id, test_code_object_events_dispatched, test_dealloc_error, test_error, test_clear, test_clear_out_of_range_watcher_id…
- test_descr: 2: test_vicious_descriptor_nonsense, test_type_lookup_mro_reference
- test_posix: 1: test_unshare_setns
- test_pyclbr: 2: test_easy, test_others
