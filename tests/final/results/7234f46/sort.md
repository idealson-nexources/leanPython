669 parts of 669; compared with 669 of /home/user/leanPython/.lake/final/rehearsal

## 1. To be explained: 0


## 2. Under a known reason, but not in the rehearsal: 0


## 3. Without a result: 1; skipped here only, new: 4

- test_type_aliases, TypeParamsExoticGlobalsTest: -11: NEW
    
    /home/user/leanPython/.lake/final/measure-lot/our/test_type_aliases.txt
- test_int: 1 skipped: "slow" conversion took only 0.011983675999999943 seconds.
    NEW
    test.test_int.IntStrDigitLimitsTests.test_denial_of_service_prevented_int_to_str
- test_int: 1 skipped: "slow" conversion took only 0.010744505000000015 seconds.
    NEW
    test.test_int.IntStrDigitLimitsTests.test_denial_of_service_prevented_str_to_int
- test_int: 1 skipped: "slow" conversion took only 0.012126910999999962 seconds.
    NEW
    test.test_int.IntSubclassStrDigitLimitsTests.test_denial_of_service_prevented_int_to_str
- test_int: 1 skipped: "slow" conversion took only 0.010861198000000072 seconds.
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

## 5. Failures of the rehearsal that are gone: 4

- test_capi.test_getargs: 1: test_weird_str_subclass
- test_posix: 1: test_unshare_setns
- test_pyclbr: 2: test_easy, test_others
