"""Unit testing framework."""
import re as _re
import sys as _sys
import time as _time
import traceback as _tb
import functools as _ft


class SkipTest(Exception): pass
class _Expected(Exception): pass


def skip(reason=""):
    def dec(f):
        f.__unittest_skip__, f.__unittest_skip_why__ = True, reason
        return f
    return dec


def skipIf(cond, reason): return skip(reason) if cond else lambda f: f
def skipUnless(cond, reason): return skipIf(not cond, reason)


def expectedFailure(f):
    f.__unittest_expecting_failure__ = True
    return f


class _Raises:
    def __init__(self, case, exc, regex=None, what="raised"):
        self.case, self.expected, self.regex = case, exc, regex

    def __enter__(self):
        return self

    def __exit__(self, t, v, tb):
        n = self.expected.__name__ if isinstance(self.expected, type) else " or ".join(c.__name__ for c in self.expected)
        if t is None:
            self.case.fail(f"{n} not raised")
        if not issubclass(t, self.expected):
            return False
        self.exception = v
        if self.regex is not None and not _re.search(self.regex, str(v)):
            self.case.fail(f'"{getattr(self.regex, "pattern", self.regex)}" does not match "{v}"')
        return True


class TestCase:
    failureException = AssertionError
    maxDiff = 640
    longMessage = True

    def __init__(self, methodName="runTest"):
        self._testMethodName = methodName
        self._cleanups = []

    def setUp(self): pass
    def tearDown(self): pass
    @classmethod
    def setUpClass(cls): pass
    @classmethod
    def tearDownClass(cls): pass

    def id(self):
        return f"{type(self).__module__}.{type(self).__qualname__}.{self._testMethodName}"

    def __str__(self):
        return f"{self._testMethodName} ({self.id()})"

    def shortDescription(self):
        d = getattr(self, self._testMethodName).__doc__
        return d.strip().split("\n")[0].strip() if d else None

    def addCleanup(self, f, /, *a, **k):
        self._cleanups.append((f, a, k))

    def doCleanups(self):
        while self._cleanups:
            f, a, k = self._cleanups.pop()
            f(*a, **k)

    def skipTest(self, reason): raise SkipTest(reason)

    def fail(self, msg=None):
        raise self.failureException(msg)

    def _msg(self, msg, std):
        return std if msg is None else f"{std} : {msg}" if self.longMessage else msg

    def _check(self, ok, msg, std):
        if not ok:
            raise self.failureException(self._msg(msg, std))

    def assertTrue(self, x, msg=None): self._check(x, msg, f"{x!r} is not true")
    def assertFalse(self, x, msg=None): self._check(not x, msg, f"{x!r} is not false")

    def assertEqual(self, a, b, msg=None):
        if not a == b:
            s = f"{a!r} != {b!r}"
            if type(a) is type(b) and isinstance(a, (list, tuple)):
                n = "Lists" if isinstance(a, list) else "Tuples"
                for i, (x, y) in enumerate(zip(a, b)):
                    if x != y:
                        s = f"{n} differ: {s}\n\nFirst differing element {i}:\n{x!r}\n{y!r}\n"
                        break
                else:
                    s = f"{n} differ: {s}\n"
            self._check(False, msg, s)
    assertListEqual = assertTupleEqual = assertDictEqual = assertSetEqual = assertMultiLineEqual = assertSequenceEqual = assertEqual

    def assertNotEqual(self, a, b, msg=None): self._check(a != b, msg, f"{a!r} == {b!r}")
    def assertIs(self, a, b, msg=None): self._check(a is b, msg, f"{a!r} is not {b!r}")
    def assertIsNot(self, a, b, msg=None): self._check(a is not b, msg, f"unexpectedly identical: {a!r}")
    def assertIsNone(self, a, msg=None): self._check(a is None, msg, f"{a!r} is not None")
    def assertIsNotNone(self, a, msg=None): self._check(a is not None, msg, "unexpectedly None")
    def assertIn(self, a, b, msg=None): self._check(a in b, msg, f"{a!r} not found in {b!r}")
    def assertNotIn(self, a, b, msg=None): self._check(a not in b, msg, f"{a!r} unexpectedly found in {b!r}")
    def assertIsInstance(self, a, c, msg=None): self._check(isinstance(a, c), msg, f"{a!r} is not an instance of {c!r}")
    def assertNotIsInstance(self, a, c, msg=None): self._check(not isinstance(a, c), msg, f"{a!r} is an instance of {c!r}")
    def assertGreater(self, a, b, msg=None): self._check(a > b, msg, f"{a!r} not greater than {b!r}")
    def assertGreaterEqual(self, a, b, msg=None): self._check(a >= b, msg, f"{a!r} not greater than or equal to {b!r}")
    def assertLess(self, a, b, msg=None): self._check(a < b, msg, f"{a!r} not less than {b!r}")
    def assertLessEqual(self, a, b, msg=None): self._check(a <= b, msg, f"{a!r} not less than or equal to {b!r}")

    def assertAlmostEqual(self, a, b, places=None, msg=None, delta=None):
        if a == b:
            return
        d = abs(a - b)
        if delta is not None:
            self._check(d <= delta, msg, f"{a!r} != {b!r} within {delta!r} delta ({d!r} difference)")
        else:
            p = 7 if places is None else places
            self._check(round(d, p) == 0, msg, f"{a!r} != {b!r} within {p} places ({d!r} difference)")

    def assertNotAlmostEqual(self, a, b, places=7, msg=None): self._check(a != b and round(abs(a - b), places) != 0, msg, f"{a!r} == {b!r} within {places} places")

    def assertCountEqual(self, a, b, msg=None):
        a, b = list(a), list(b)
        r = b[:]
        ok = len(a) == len(b)
        for x in a:
            if x in r:
                r.remove(x)
            else:
                ok = False
        self._check(ok, msg, f"Element counts were not equal:\nFirst has {a!r}, Second has {b!r}")

    def assertRegex(self, s, r, msg=None): self._check(_re.search(r, s), msg, f"Regex didn't match: {getattr(r, 'pattern', r)!r} not found in {s!r}")
    def assertNotRegex(self, s, r, msg=None): self._check(not _re.search(r, s), msg, f"Regex matched: {getattr(r, 'pattern', r)!r} in {s!r}")

    def assertRaises(self, exc, f=None, *a, **k):
        r = _Raises(self, exc)
        if f is None:
            return r
        with r:
            f(*a, **k)

    def assertRaisesRegex(self, exc, regex, f=None, *a, **k):
        r = _Raises(self, exc, regex)
        if f is None:
            return r
        with r:
            f(*a, **k)

    def subTest(self, msg=None, **params):
        import contextlib
        return contextlib.nullcontext()

    # -- running
    def _call(self, f):
        f()

    def run(self, result=None):
        result = result if result is not None else TestResult()
        result.testsRun += 1
        f = getattr(self, self._testMethodName)
        for o in (f, type(self)):
            if getattr(o, "__unittest_skip__", False):
                result.add("skipped", self, o.__unittest_skip_why__)
                return result
        xf = getattr(f, "__unittest_expecting_failure__", False)
        kind, info = "ok", None
        try:
            try:
                self._call(self.setUp)
                try:
                    self._call(f)
                finally:
                    self._call(self.tearDown)
            finally:
                self.doCleanups()
        except SkipTest as e:
            kind, info = "skipped", str(e)
        except self.failureException as e:
            kind, info = "failure", _tb.format_exc()
        except Exception as e:
            kind, info = "error", _tb.format_exc()
        if xf:
            kind = "expected failure" if kind in ("failure", "error") else "unexpected success"
        result.add(kind, self, info)
        return result

    __call__ = run

    def debug(self):
        self.setUp()
        getattr(self, self._testMethodName)()
        self.tearDown()


class IsolatedAsyncioTestCase(TestCase):
    async def asyncSetUp(self): pass
    async def asyncTearDown(self): pass

    def run(self, result=None):
        import asyncio
        import inspect
        self._loop = asyncio.new_event_loop()

        def call(f):
            if f.__name__ == "setUp":
                f()
                f = self.asyncSetUp
            elif f.__name__ == "tearDown":
                self._loop.run_until_complete(self.asyncTearDown())
            r = f()
            if inspect.isawaitable(r):
                self._loop.run_until_complete(r)
        self._call = call
        return super().run(result)


class TestResult:
    def __init__(self, stream=None, verbosity=1):
        self.testsRun = 0
        self.failures, self.errors, self.skipped, self.expectedFailures, self.unexpectedSuccesses = [], [], [], [], []
        self._s, self._v = stream, verbosity

    def add(self, kind, test, info):
        dst = {"failure": self.failures, "error": self.errors, "skipped": self.skipped, "expected failure": self.expectedFailures}.get(kind)
        if dst is not None:
            dst.append((test, info))
        elif kind != "ok":
            self.unexpectedSuccesses.append(test)
        if self._s is not None:
            if self._v > 1:
                w = {"ok": "ok", "failure": "FAIL", "error": "ERROR", "skipped": f"skipped {info!r}"}.get(kind, kind)
                self._s.write(f"{test} ... {w}\n")
            elif self._v == 1:
                self._s.write({"ok": ".", "failure": "F", "error": "E", "skipped": "s", "expected failure": "x"}.get(kind, "u"))

    def wasSuccessful(self):
        return not (self.failures or self.errors or self.unexpectedSuccesses)


class TestSuite:
    def __init__(self, tests=()):
        self._tests = list(tests)

    def addTest(self, t): self._tests.append(t)
    def addTests(self, ts): self._tests.extend(ts)
    def __iter__(self): return iter(self._tests)
    def countTestCases(self): return sum(t.countTestCases() if isinstance(t, TestSuite) else 1 for t in self._tests)

    def run(self, result):
        cur = None
        for t in self._tests:
            if isinstance(t, TestSuite):
                t.run(result)
                continue
            if type(t) is not cur:
                if cur is not None:
                    cur.tearDownClass()
                cur = type(t)
                cur.setUpClass()
            t.run(result)
        if cur is not None:
            cur.tearDownClass()
        return result


class TestLoader:
    testMethodPrefix = "test"

    def getTestCaseNames(self, c):
        return sorted(n for n in dir(c) if n.startswith("test") and callable(getattr(c, n)))

    def loadTestsFromTestCase(self, c):
        return TestSuite(map(c, self.getTestCaseNames(c)))

    def loadTestsFromModule(self, m):
        return TestSuite(self.loadTestsFromTestCase(v) for n, v in sorted(vars(m).items())
                         if isinstance(v, type) and issubclass(v, TestCase) and v not in (TestCase, IsolatedAsyncioTestCase))


defaultTestLoader = TestLoader()


class TextTestRunner:
    def __init__(self, stream=None, descriptions=True, verbosity=1, failfast=False, **kw):
        self.stream, self.verbosity = stream or _sys.stderr, verbosity

    def run(self, suite):
        w = self.stream.write
        r = TestResult(self.stream, self.verbosity)
        t = _time.perf_counter()
        suite.run(r)
        t = _time.perf_counter() - t
        w("\n" if self.verbosity else "")
        for name, items in (("ERROR", r.errors), ("FAIL", r.failures)):
            for test, tb in items:
                w(f"{'=' * 70}\n{name}: {test}\n{'-' * 70}\n{tb}\n")
        w(f"{'-' * 70}\nRan {r.testsRun} test{'' if r.testsRun == 1 else 's'} in {t:.3f}s\n\n")
        ex = [f"{n}={len(x)}" for n, x in (("failures", r.failures), ("errors", r.errors), ("skipped", r.skipped), ("expected failures", r.expectedFailures),
                                           ("unexpected successes", r.unexpectedSuccesses)) if x]
        w(("OK" if r.wasSuccessful() else "FAILED") + (f" ({', '.join(ex)})" if ex else "") + "\n")
        return r


def main(module="__main__", argv=None, exit=True, verbosity=1, **kw):
    argv = _sys.argv if argv is None else argv
    if "-v" in argv:
        verbosity = 2
    m = _sys.modules[module] if isinstance(module, str) else module
    names = [a for a in argv[1:] if not a.startswith("-")]
    if names:
        s = TestSuite()
        for n in names:
            c, _, f = n.partition(".")
            s.addTests([getattr(m, c)(f)] if f else defaultTestLoader.loadTestsFromTestCase(getattr(m, c)))
    else:
        s = defaultTestLoader.loadTestsFromModule(m)
    r = TextTestRunner(verbosity=verbosity).run(s)
    if exit:
        _sys.exit(not r.wasSuccessful())
