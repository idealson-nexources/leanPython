669 parts of 669; compared with 669 of /home/user/leanPython/.lake/final/rehearsal

## 1. To be explained: 0


## 2. Under a known reason, but not in the rehearsal: 0


## 3. Without a result: 0; skipped here only, new: 4

- test_int: 1 skipped: "slow" conversion took only 0.006939886000000006 seconds.
    NEW
    test.test_int.IntStrDigitLimitsTests.test_denial_of_service_prevented_int_to_str
- test_int: 1 skipped: "slow" conversion took only 0.005969606000000016 seconds.
    NEW
    test.test_int.IntStrDigitLimitsTests.test_denial_of_service_prevented_str_to_int
- test_int: 1 skipped: "slow" conversion took only 0.0069952819999999916 seconds.
    NEW
    test.test_int.IntSubclassStrDigitLimitsTests.test_denial_of_service_prevented_int_to_str
- test_int: 1 skipped: "slow" conversion took only 0.00608578999999998 seconds.
    NEW
    test.test_int.IntSubclassStrDigitLimitsTests.test_denial_of_service_prevented_str_to_int
- test_perf_profiler: 8 skipped, expected: limit in the README: `perf` cannot show Python functions; skipped as on a platform without that support (failed in the rehearsal)

## 4. Reasons that nothing used

- limit: Python code does not run on the first thread of the process
    test_posix\.\S*test_unshare_setns
    failed in test_posix in the rehearsal, not now
- cpython: the suite of the run is reached through a symbolic link (CPython fails too)
    test_unittest\.\S*testSelectedTestNamesFunctionalTest
    not in the rehearsal either
- limit: slower: the server of the test waits 1 ms for the client (three times of four; run without root only)
    test_httpservers\.\S*test_large_content_length_truncated
    not in the rehearsal either

## 5. Failures of the rehearsal that are gone: 3

- test_posix: 1: test_unshare_setns
- test_pyclbr: 2: test_easy, test_others
