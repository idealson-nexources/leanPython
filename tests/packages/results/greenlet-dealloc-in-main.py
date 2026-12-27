"""one pass of the test, unchanged; what each reading of the memory gave, on one line"""
import sys, unittest, time
# results: e281e6d/greenlet-dealloc-in-main.txt; c is CPython 3.12.13, o LeanPython, load four busy loops beside three passes at once (o-load was stopped after 83 passes)
from greenlet.tests.test_leaks import TestLeaks as T
seen = []; real = T.get_process_uss
def get(self): u = real(self); seen.append(u); return u
T.get_process_uss = get; a = time.time()
r = unittest.TestResult(); T("test_untracked_memory_doesnt_increase_unfinished_thread_dealloc_in_main").run(r)
# 1 at the start, 3 for each round (before, full, after), 1 at the end
n = (len(seen) - 2) // 3; bad = r.failures + r.errors; s = seen
print("FAIL" if bad else "SKIP" if r.skipped else "ok", "rounds", n, "MB first %.1f last %.1f grown %.1f" % (s[1] / 2**20, s[-1] / 2**20, (s[-1] - s[1]) / 2**20), "seconds %.0f" % (time.time() - a), bad[0][1].strip().split("\n")[-1] if bad else "")
