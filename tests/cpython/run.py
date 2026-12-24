"""Run one file of CPython's own test suite: run.py name [test ...]. A line SKIP for each test skipped, with the reason, then a line RESULT, or
nothing if it crashed. CPython runs this file too: `skips.py` compares."""
import importlib
import os
import signal
import sys
import time
import unittest

# a panic of Lean, which would only write to stderr and go on, stops the program: read when it happens, by the processes of the tests too
os.environ["LEAN_ABORT_ON_PANIC"] = "1"
# our replacements of these packages do not cover what the suite wants of them
sys.modules["hypothesis"] = sys.modules["numpy"] = None
from test import support


def check_impl_detail(**guards):
    """What CPython's suite keeps for CPython is run here too: messages, details that programs come to rely on."""
    guards, default = support._parse_guards(guards)
    return guards.get("cpython", default)


support.check_impl_detail = check_impl_detail
limit = 0
# the alarm rang during the test that runs
rang = False


class TooSlow(BaseException):
    pass


def on_alarm(number, frame):
    global rang
    if frame is None or not frame.f_code.co_filename.endswith(
            ("unittest/case.py", "contextlib.py", "unittest/result.py", "unittest/runner.py", "unittest/suite.py")):
        rang = True
        raise TooSlow("test too slow")


def after_alarm(err):
    """The alarm may ring in a `__del__` or in a callback, where its exception is only printed: the test goes on, short of what that code had to do,
    and fails later on something else (`1 != 0` in `test_trashcan_python_class2`). It is too slow, whatever it says; what it says is shown first."""
    if not rang or issubclass(err[0], TooSlow):
        return err
    slow = TooSlow("test too slow: it failed after the alarm")
    slow.__cause__ = err[1]
    return TooSlow, slow, None


class Result(unittest.TextTestResult):
    def addFailure(self, test, err):
        super().addFailure(test, after_alarm(err))

    def addError(self, test, err):
        super().addError(test, after_alarm(err))

    def addSubTest(self, test, subtest, err):
        super().addSubTest(test, subtest, err and after_alarm(err))

    def startTest(self, test):
        global rang
        super().startTest(test)
        rang = False
        if limit:
            signal.signal(signal.SIGALRM, on_alarm)
            signal.setitimer(signal.ITIMER_REAL, limit, limit)

    def stopTest(self, test):
        if limit:
            signal.setitimer(signal.ITIMER_REAL, 0)
        super().stopTest(test)


def deeper(n, f):
    """Call f below n frames: regrtest has that many, and test_tracemalloc counts them."""
    return f() if n == 0 else deeper(n - 1, f)


# processes started by the tests (multiprocessing) import this file again: they must not run them
if __name__ == "__main__":
    name = sys.argv[1]
    start = time.time()
    sys.stdout.reconfigure(errors="backslashreplace")
    support.verbose = 0
    support.use_resources = ["cpu", "subprocess", "urlfetch"]
    sources = os.path.dirname(os.path.dirname(os.path.realpath(support.TEST_HOME_DIR)))
    if name == "test_idle" and os.path.isdir(sources + "/Lib/idlelib/idle_test"):
        # these tests are not installed with the package
        import idlelib
        idlelib.__path__.append(sources + "/Lib/idlelib")
    if name == "test_asdl_parser":
        # it reads `Parser/` beside the suite, and asks this first
        import sysconfig
        sysconfig.is_python_build = lambda: True
    module = importlib.import_module("test." + name)
    loader = unittest.defaultTestLoader
    suite = loader.loadTestsFromNames(sys.argv[2:], module) if len(sys.argv) > 2 else loader.loadTestsFromModule(module)
    # seconds for one test, 0 for no limit: these files use the alarm themselves or wait on purpose
    limit = int(os.environ.get("LIMIT", "20"))
    if name.split(".")[0] in ("test_signal", "test_selectors", "test_asyncio", "test_file_eintr", "test_socket", "test_threading",
                              "test_subprocess", "test_select", "test_poll", "test_epoll"):
        limit = 0
    r = deeper(12, lambda: unittest.TextTestRunner(verbosity=0, stream=sys.stdout, resultclass=Result).run(suite))
    for test, reason in r.skipped:
        print("SKIP", test.id() if hasattr(test, "id") else test, "|", " ".join(str(reason).split()))
    sys.stdout.flush()
    print("RESULT", name, "run", r.testsRun, "fail", len(r.failures), "err", len(r.errors), "skip", len(r.skipped),
          f"{time.time() - start:.1f}", flush=True)
    # threads left by a failed test must not keep the process
    os._exit(bool(r.failures or r.errors))
