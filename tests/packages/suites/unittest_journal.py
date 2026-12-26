"""journal.py for suites that unittest runs:   unittest_journal.py SCRIPT ARGUMENT ...     Runs the script; each test that starts and each result is written at once."""
import os, runpy, sys, unittest
P = os.environ["JOURNAL"]
DONE = set()
if os.path.exists(P):
    with open(P) as h: DONE = {l.split("\t")[1] for l in h if l[0] in "RX"}


def put(*a):
    with open(P, "a") as h: h.write("\t".join(map(str, a)) + "\n")


def name(t): return t.id().encode("ascii", "backslashreplace").decode().replace("\t", "\\t").replace("\n", "\\n")


T = unittest.TestResult; start = T.startTest


def startTest(self, test): put("S", name(test)); start(self, test)


def note(method, what):
    old = getattr(T, method)
    def f(self, test, *a):
        if what != "sub": put("R", name(test), what)
        elif a[1] is not None: put("R", name(a[0]), "failed"); return old(self, test, *a)  # a subtest: the name of the whole is that of the test
        return old(self, test, *a)
    setattr(T, method, f)


T.startTest = startTest
for m, w in ("addSuccess", "passed"), ("addFailure", "failed"), ("addError", "error"), ("addSkip", "skipped"), ("addExpectedFailure", "xfailed"), ("addUnexpectedSuccess", "xpassed"), ("addSubTest", "sub"): note(m, w)
run = unittest.TestCase.run
unittest.TestCase.run = lambda self, result=None: None if name(self) in DONE else run(self, result)
sys.argv = sys.argv[1:]; sys.path[0] = os.path.dirname(os.path.abspath(sys.argv[0])); code = 0
try: runpy.run_path(sys.argv[0], run_name="__main__")
except SystemExit as e: code = e.code
put("E", "end"); sys.exit(code)
