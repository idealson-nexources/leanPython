"""Unit testing framework."""
import contextlib as _contextlib
import re as _re
import sys as _sys
import time as _time
import traceback as _tb
import functools as _ft


class SkipTest(Exception): pass
_missing = object()


def _safe(x, short=False):
    try:
        r = repr(x)
    except Exception:
        r = object.__repr__(x)
    return r[:80] + " [truncated]..." if short and len(r) > 80 else r


def _short(a, b):
    """The two representations, with a long common prefix abbreviated."""
    a, b = _safe(a), _safe(b)
    if max(len(a), len(b)) <= 80:
        return a, b
    n = 0
    while n < min(len(a), len(b)) and a[n] == b[n]:
        n += 1

    def cut(s, pre, suf):
        k = len(s) - pre - suf
        return f"{s[:pre]}[{k} chars]{s[len(s) - suf:]}" if k > 12 else s
    room = 80 - (max(len(a), len(b)) - n)
    if room > 5 + 12 + 5:
        p = cut(a[:n], 5, 5)
        return p + a[n:], p + b[n:]
    p = cut(a[:n], 5, 5)
    return p + cut(a[n:], 5, 5), p + cut(b[n:], 5, 5)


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
    def __init__(self, case, exc, regex=None, msg=None):
        self.case, self.expected, self.regex, self.msg = case, exc, regex, msg

    def _run(self, name, args, kw):
        if not args:
            self.msg = kw.pop("msg", None)
            if kw:
                raise TypeError(f"{name}() got an unexpected keyword argument {next(iter(kw))!r}")
            return self
        with self:
            args[0](*args[1:], **kw)

    def __enter__(self):
        return self

    def _name(self):
        e = self.expected
        return e.__name__ if isinstance(e, type) else str(e)

    def _fail(self, m):
        raise self.case.failureException(self.case._msg(self.msg, m))

    def __exit__(self, t, v, tb):
        if t is None:
            self._fail(f"{self._name()} not raised")
        if not issubclass(t, self.expected):
            return False
        self.exception = v
        if self.regex is not None and not _re.search(self.regex, str(v)):
            self._fail(f'"{getattr(self.regex, "pattern", self.regex)}" does not match "{v}"')
        return True


class _Warns(_Raises):
    def __enter__(self):
        import warnings
        self._cm = warnings.catch_warnings(record=True)
        self.warnings = self._cm.__enter__()
        warnings.simplefilter("always")
        return self

    def __exit__(self, t, v, tb):
        self._cm.__exit__(t, v, tb)
        if t is not None:
            return
        first = None
        for m in self.warnings:
            if not isinstance(m.message, self.expected):
                continue
            first = first or m.message
            if self.regex is not None and not _re.search(self.regex, str(m.message)):
                continue
            self.warning, self.filename, self.lineno = m.message, m.filename, m.lineno
            return
        if first is not None:
            self._fail(f'"{getattr(self.regex, "pattern", self.regex)}" does not match "{first}"')
        self._fail(f"{self._name()} not triggered")


class _Logs:
    def __init__(self, case, logger, level, none):
        import logging
        self.case, self.none = case, none
        self.logger = logger if isinstance(logger, logging.Logger) else logging.getLogger(logger)
        self.level = logging.getLevelNamesMapping().get(level, level) if level else logging.INFO

    def __enter__(self):
        import logging
        self.records, self.output = [], []
        fmt = logging.Formatter("%(levelname)s:%(name)s:%(message)s")

        class H(logging.Handler):
            def emit(h, r):
                self.records.append(r)
                self.output.append(fmt.format(r))
        lg = self.logger
        self._old = lg.handlers[:], lg.level, lg.propagate
        h = H()
        h.setLevel(self.level)
        lg.handlers, lg.propagate = [h], False
        lg.setLevel(self.level)
        return None if self.none else self

    def __exit__(self, t, v, tb):
        import logging
        lg = self.logger
        lg.handlers, lg.propagate = self._old[0], self._old[2]
        lg.setLevel(self._old[1])
        if t is not None:
            return False
        if self.none and self.records:
            raise self.case.failureException(f"Unexpected logs found: {self.output!r}")
        if not self.none and not self.records:
            raise self.case.failureException(f"no logs of level {logging.getLevelName(self.level)} or higher triggered on {lg.name}")


class TestCase:
    failureException = AssertionError
    maxDiff = 640
    longMessage = True
    _class_cleanups = []

    def __init__(self, methodName="runTest"):
        self._testMethodName = methodName
        self._cleanups = []
        self._eq = {}
        self._outcome = None

    def __init_subclass__(cls, **kw):
        cls._class_cleanups = []
        super().__init_subclass__(**kw)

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

    def __repr__(self):
        return f"<{type(self).__module__}.{type(self).__qualname__} testMethod={self._testMethodName}>"

    def __eq__(self, o):
        return self._testMethodName == o._testMethodName if type(self) is type(o) else NotImplemented

    def __hash__(self):
        return hash((type(self), self._testMethodName))

    def countTestCases(self):
        return 1

    def defaultTestResult(self):
        return TestResult()

    def shortDescription(self):
        d = getattr(self, self._testMethodName).__doc__
        return d.strip().split("\n")[0].strip() if d else None

    def addCleanup(self, f, /, *a, **k):
        self._cleanups.append((f, a, k))

    @classmethod
    def addClassCleanup(cls, f, /, *a, **k):
        cls._class_cleanups.append((f, a, k))

    @classmethod
    def doClassCleanups(cls):
        while cls._class_cleanups:
            f, a, k = cls._class_cleanups.pop()
            f(*a, **k)

    def enterContext(self, cm):
        r = cm.__enter__()
        self.addCleanup(cm.__exit__, None, None, None)
        return r

    def doCleanups(self):
        while self._cleanups:
            f, a, k = self._cleanups.pop()
            self._try(lambda: f(*a, **k))

    def skipTest(self, reason):
        raise SkipTest(reason)

    def fail(self, msg=None):
        raise self.failureException(msg)

    def _msg(self, msg, std):
        return std if msg is None else f"{std} : {msg}" if self.longMessage else msg

    def _check(self, ok, msg, std):
        if not ok:
            raise self.failureException(self._msg(msg, std))

    def assertTrue(self, x, msg=None): self._check(x, msg, f"{x!r} is not true")
    def assertFalse(self, x, msg=None): self._check(not x, msg, f"{x!r} is not false")

    def _diff(self, a, b, msg, head, more=""):
        import difflib
        import pprint
        x, y = (v.splitlines() if isinstance(v, str) else pprint.pformat(v).splitlines() for v in (a, b))
        d = "\n" + "\n".join(difflib.ndiff(x, y))
        if self.maxDiff is not None and len(d) > self.maxDiff:
            d = f"\nDiff is {len(d)} characters long. Set self.maxDiff to None to see it."
        raise self.failureException(self._msg(msg, head + more + d))

    def addTypeEqualityFunc(self, t, f):
        self._eq[t] = f

    def assertEqual(self, a, b, msg=None):
        if type(a) is type(b):
            f = self._eq.get(type(a))
            if f is None:
                f = {list: self.assertListEqual, tuple: self.assertTupleEqual, dict: self.assertDictEqual, set: self.assertSetEqual,
                     frozenset: self.assertSetEqual, str: self.assertMultiLineEqual}.get(type(a))
            if f is not None:
                return (getattr(self, f) if isinstance(f, str) else f)(a, b, msg=msg)
        if not a == b:
            raise self.failureException(self._msg(msg, "%s != %s" % _short(a, b)))

    def assertSequenceEqual(self, a, b, msg=None, seq_type=None):
        name = seq_type.__name__ if seq_type else "sequence"
        for v, w in (a, "First"), (b, "Second"):
            if seq_type and not isinstance(v, seq_type):
                raise self.failureException(f"{w} sequence is not a {name}: {repr(v)}")
        if a == b:
            return
        more, n, m = "", len(a), len(b)
        for i in range(min(n, m)):
            if a[i] != b[i]:
                more = "\n\nFirst differing element %d:\n%s\n%s\n" % ((i,) + _short(a[i], b[i]))
                break
        else:
            more = "\n" if n != m or seq_type is None or type(a) == type(b) else ""
            if n == m:
                more = ""
        if n != m:
            w, v, k = ("First", a, m) if n > m else ("Second", b, n)
            more += f"\n{w} {name} contains {abs(n - m)} additional elements.\nFirst extra element {k}:\n{_safe(v[k])}\n"
        self._diff(a, b, msg, "%ss differ: %s != %s" % ((name.capitalize(),) + _short(a, b)), more)

    def assertListEqual(self, a, b, msg=None): self.assertSequenceEqual(a, b, msg, list)
    def assertTupleEqual(self, a, b, msg=None): self.assertSequenceEqual(a, b, msg, tuple)

    def assertDictEqual(self, a, b, msg=None):
        self.assertIsInstance(a, dict, "First argument is not a dictionary")
        self.assertIsInstance(b, dict, "Second argument is not a dictionary")
        if a != b:
            self._diff(a, b, msg, "%s != %s" % _short(a, b))

    def assertSetEqual(self, a, b, msg=None):
        out = []
        for x, w in (a.difference(b), "first"), (b.difference(a), "second"):
            if x:
                out.append(f"Items in the {w} set but not the {'second' if w == 'first' else 'first'}:")
                out += map(repr, x)
        if out:
            raise self.failureException(self._msg(msg, "\n".join(out)))

    def assertMultiLineEqual(self, a, b, msg=None):
        self.assertIsInstance(a, str, "First argument is not a string")
        self.assertIsInstance(b, str, "Second argument is not a string")
        if a != b:
            import difflib
            x, y = a.splitlines(True), b.splitlines(True)
            if len(x) == 1 and a.strip("\r\n") == a:
                x, y = [a + "\n"], [v + "\n" for v in b.split("\n")]
            d = "\n" + "".join(difflib.ndiff(x, y))
            if self.maxDiff is not None and len(d) > self.maxDiff:
                d = f"\nDiff is {len(d)} characters long. Set self.maxDiff to None to see it."
            raise self.failureException(self._msg(msg, "%s != %s" % _short(a, b) + d))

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
        seen, diffs = [], []
        for x in a + b:
            if x in seen:
                continue
            seen.append(x)
            if a.count(x) != b.count(x):
                diffs.append(f"First has {a.count(x)}, Second has {b.count(x)}:  {x!r}")
        if diffs:
            raise self.failureException(self._msg(msg, "Element counts were not equal:\n" + "\n".join(diffs)))

    def assertRegex(self, s, r, msg=None): self._check(_re.search(r, s), msg, f"Regex didn't match: {getattr(r, 'pattern', r)!r} not found in {s!r}")
    def assertNotRegex(self, s, r, msg=None): self._check(not _re.search(r, s), msg, f"Regex matched: {getattr(r, 'pattern', r)!r} in {s!r}")

    def assertRaises(self, exc, *a, **k): return _Raises(self, exc)._run("assertRaises", a, k)
    def assertRaisesRegex(self, exc, regex, *a, **k): return _Raises(self, exc, regex)._run("assertRaisesRegex", a, k)
    def assertWarns(self, w, *a, **k): return _Warns(self, w)._run("assertWarns", a, k)
    def assertWarnsRegex(self, w, regex, *a, **k): return _Warns(self, w, regex)._run("assertWarnsRegex", a, k)
    def assertLogs(self, logger=None, level=None): return _Logs(self, logger, level, False)
    def assertNoLogs(self, logger=None, level=None): return _Logs(self, logger, level, True)

    # -- running
    @_contextlib.contextmanager
    def subTest(self, msg=_missing, **params):
        old = self._sub
        self._sub = st = _SubTest(self, msg, {**(old.params if old else {}), **params})
        try:
            yield
        except SkipTest as e:
            self._result.addSkip(st, str(e))
        except (KeyboardInterrupt, SystemExit):
            raise
        except BaseException as e:
            if self._result is None:
                raise
            self._ok = False
            err = (type(e), e, e.__traceback__)
            if self._expecting:
                self._err = err
            else:
                self._result.addSubTest(self, st, err)
        else:
            if self._result is not None:
                self._result.addSubTest(self, st, None)
        finally:
            self._sub = old

    _sub = _result = None
    _expecting = False

    def _call(self, f):
        if f() is not None and f.__name__.startswith("test"):
            import warnings
            warnings.warn(f"It is deprecated to return a value that is not None from a test case ({f})", DeprecationWarning, stacklevel=3)

    def _try(self, f):
        """Run one step and report how it ends; True when it succeeded."""
        try:
            f()
            return True
        except KeyboardInterrupt:
            raise
        except SkipTest as e:
            self._ok = False
            self._result.addSkip(self, str(e))
        except BaseException as e:
            self._ok = False
            err = (type(e), e, e.__traceback__)
            if self._expecting:
                self._err = err
            elif isinstance(e, self.failureException):
                self._result.addFailure(self, err)
            else:
                self._result.addError(self, err)
        return False

    def run(self, result=None):
        result = self.defaultTestResult() if result is None else result
        result.startTest(self)
        try:
            f = getattr(self, self._testMethodName)
            for o in (type(self), f):
                if getattr(o, "__unittest_skip__", False):
                    result.addSkip(self, o.__unittest_skip_why__)
                    return result
            self._result, self._ok, self._err = result, True, None
            self._expecting = getattr(f, "__unittest_expecting_failure__", False) or getattr(type(self), "__unittest_expecting_failure__", False)
            if self._try(lambda: self._call(self.setUp)):
                self._try(lambda: self._call(f))
                self._try(lambda: self._call(self.tearDown))
            self.doCleanups()
            if self._expecting and self._err:
                result.addExpectedFailure(self, self._err)
            elif self._ok:
                result.addUnexpectedSuccess(self) if self._expecting else result.addSuccess(self)
            return result
        finally:
            self._result = None
            result.stopTest(self)

    def __call__(self, *a, **k):
        return self.run(*a, **k)

    def debug(self):
        self.setUp()
        getattr(self, self._testMethodName)()
        self.tearDown()
        while self._cleanups:
            f, a, k = self._cleanups.pop()
            f(*a, **k)


class _SubTest:
    def __init__(self, test, msg, params):
        self.test_case, self.message, self.params = test, msg, params
        self.failureException = test.failureException

    def _desc(self):
        r = [] if self.message is _missing else [f"[{self.message}]"]
        if self.params:
            r.append("(" + ", ".join(f"{k}={v!r}" for k, v in self.params.items()) + ")")
        return " ".join(r) or "(<subtest>)"

    def id(self):
        return f"{self.test_case.id()} {self._desc()}"

    def shortDescription(self):
        return self.test_case.shortDescription()

    def __str__(self):
        return f"{self.test_case} {self._desc()}"


class FunctionTestCase(TestCase):
    def __init__(self, testFunc, setUp=None, tearDown=None, description=None):
        super().__init__()
        self._f, self._a, self._b, self._d = testFunc, setUp, tearDown, description

    def setUp(self): self._a and self._a()
    def tearDown(self): self._b and self._b()
    def runTest(self): self._f()
    def id(self): return self._f.__name__
    def shortDescription(self): return self._d


class IsolatedAsyncioTestCase(TestCase):
    async def asyncSetUp(self): pass
    async def asyncTearDown(self): pass

    def addAsyncCleanup(self, f, /, *a, **k):
        self.addCleanup(lambda: self._loop.run_until_complete(f(*a, **k)))

    async def enterAsyncContext(self, cm):
        r = await cm.__aenter__()
        self.addAsyncCleanup(cm.__aexit__, None, None, None)
        return r

    def _call(self, f):
        import inspect
        if f.__name__ == "setUp":
            f()
            f = self.asyncSetUp
        elif f.__name__ == "tearDown":
            self._loop.run_until_complete(self.asyncTearDown())
        r = f()
        if inspect.isawaitable(r):
            self._loop.run_until_complete(r)

    def run(self, result=None):
        import asyncio
        self._loop = asyncio.new_event_loop()
        try:
            return super().run(result)
        finally:
            self._loop.close()


class TestResult:
    showAll = dots = False

    def __init__(self, stream=None, descriptions=None, verbosity=None):
        self.testsRun, self.shouldStop, self.failfast, self.buffer, self.tb_locals = 0, False, False, False, False
        self.failures, self.errors, self.skipped, self.expectedFailures, self.unexpectedSuccesses = [], [], [], [], []
        self.collectedDurations = []

    def startTestRun(self): pass
    def stopTestRun(self): pass
    def startTest(self, test): self.testsRun += 1
    def stopTest(self, test): pass
    def addSuccess(self, test): pass

    def _fmt(self, err):
        _, e, tb = err
        while tb and tb.tb_frame.f_code.co_filename.startswith("<frozen "):
            tb = tb.tb_next
        lines = list(_tb.format_exception(type(e), e, tb))
        out, skip = [], False
        for x in "".join(lines).splitlines(True):  # hide the frames of the framework itself
            if x.startswith('  File "'):
                skip = x.startswith(('  File "<frozen unittest', '  File "<frozen contextlib'))
            elif not x.startswith("    "):
                skip = False
            if not skip:
                out.append(x)
        return "".join(x for i, x in enumerate(out) if not (x.startswith("Traceback (") and not out[i + 1:i + 2][0:1][0].startswith('  File "')))

    def _bad(self, dst, test, err):
        dst.append((test, self._fmt(err)))
        if self.failfast:
            self.stop()

    def addError(self, test, err): self._bad(self.errors, test, err)
    def addFailure(self, test, err): self._bad(self.failures, test, err)

    def addSubTest(self, test, subtest, err):
        if err is not None:
            self._bad(self.failures if issubclass(err[0], test.failureException) else self.errors, subtest, err)

    def addSkip(self, test, reason): self.skipped.append((test, reason))
    def addExpectedFailure(self, test, err): self.expectedFailures.append((test, self._fmt(err)))
    def addUnexpectedSuccess(self, test): self.unexpectedSuccesses.append(test)
    def stop(self): self.shouldStop = True

    def wasSuccessful(self):
        return not (self.failures or self.errors or self.unexpectedSuccesses)

    def __repr__(self):
        return f"<{type(self).__module__}.{type(self).__qualname__} run={self.testsRun} errors={len(self.errors)} failures={len(self.failures)}>"


class TextTestResult(TestResult):
    __module__ = "unittest.runner"
    separator1, separator2 = "=" * 70, "-" * 70

    def __init__(self, stream, descriptions=True, verbosity=1, **kw):
        super().__init__()
        self.stream, self.descriptions, self.showAll, self.dots, self._new = stream, descriptions, verbosity > 1, verbosity == 1, True

    def getDescription(self, test):
        d = test.shortDescription()
        return f"{test}\n{d}" if self.descriptions and d else str(test)

    def _say(self, word, dot, test=None):
        w = self.stream.write
        if self.showAll:
            if self._new and test is not None:
                if isinstance(test, _SubTest):
                    w("  ")
                w(self.getDescription(test) + " ... ")
            w(word + "\n")
            self._new = True
        elif self.dots:
            w(dot)

    def startTest(self, test):
        super().startTest(test)
        if self.showAll:
            self.stream.write(self.getDescription(test) + " ... ")
            self._new = False

    def addSuccess(self, test):
        self._say("ok", ".", test)

    def addError(self, test, err):
        super().addError(test, err)
        self._say("ERROR", "E", test)

    def addFailure(self, test, err):
        super().addFailure(test, err)
        self._say("FAIL", "F", test)

    def addSubTest(self, test, subtest, err):
        super().addSubTest(test, subtest, err)
        if err is not None:
            bad = issubclass(err[0], test.failureException)
            if self.showAll and not self._new:
                self.stream.write("\n")
                self._new = True
            self._say("FAIL" if bad else "ERROR", "F" if bad else "E", subtest)

    def addSkip(self, test, reason):
        super().addSkip(test, reason)
        self._say(f"skipped {reason!r}", "s", test)

    def addExpectedFailure(self, test, err):
        super().addExpectedFailure(test, err)
        self._say("expected failure", "x", test)

    def addUnexpectedSuccess(self, test):
        super().addUnexpectedSuccess(test)
        self._say("unexpected success", "u", test)

    def printErrors(self):
        w = self.stream.write
        if self.dots or self.showAll:
            w("\n")
        for name, items in ("ERROR", self.errors), ("FAIL", self.failures):
            for test, tb in items:
                w(f"{self.separator1}\n{name}: {self.getDescription(test)}\n{self.separator2}\n{tb}\n")
        if self.unexpectedSuccesses:
            w(self.separator1 + "\n")
            for t in self.unexpectedSuccesses:
                w(f"UNEXPECTED SUCCESS: {self.getDescription(t)}\n")


class _Holder:
    """Stands for class level set-up in error reports."""

    def __init__(self, d):
        self._d = d

    def id(self): return self._d
    def __str__(self): return self._d
    def shortDescription(self): return None


class TestSuite:
    def __init__(self, tests=()):
        self._tests = list(tests)

    def addTest(self, t): self._tests.append(t)
    def addTests(self, ts): self._tests.extend(ts)
    def __iter__(self): return iter(self._tests)
    def countTestCases(self): return sum(t.countTestCases() for t in self._tests)

    def _flat(self):
        for t in self._tests:
            if isinstance(t, TestSuite):
                yield from t._flat()
            else:
                yield t

    def _fixture(self, result, o, name, label):
        f = getattr(o, name, None)
        try:
            if f:
                f()
            return True
        except SkipTest as e:
            result.addSkip(_Holder(f"{name} ({label})"), str(e))
        except Exception as e:
            result.addError(_Holder(f"{name} ({label})"), (type(e), e, e.__traceback__))
        return False

    def run(self, result, debug=False):
        cur = mod = None
        ok = mok = True

        def leave():
            if cur is not None and not getattr(cur, "__unittest_skip__", False):
                if ok:
                    self._fixture(result, cur, "tearDownClass", label)
                self._fixture(result, cur, "doClassCleanups", label)
        for t in self._flat():
            if result.shouldStop:
                break
            if type(t) is not cur:
                leave()
                m = type(t).__module__
                if m != mod:
                    if mod is not None and mok:
                        self._fixture(result, _sys.modules.get(mod), "tearDownModule", mod)
                    mod, mok = m, self._fixture(result, _sys.modules.get(m), "setUpModule", m)
                cur, label = type(t), f"{m}.{type(t).__qualname__}"
                ok = mok and (getattr(cur, "__unittest_skip__", False) or self._fixture(result, cur, "setUpClass", label))
            if ok:
                t.run(result)
        leave()
        if mod is not None and mok:
            self._fixture(result, _sys.modules.get(mod), "tearDownModule", mod)
        return result

    __call__ = run


class TestLoader:
    testMethodPrefix = "test"
    sortTestMethodsUsing = suiteClass = None

    def getTestCaseNames(self, c):
        return sorted(n for n in dir(c) if n.startswith(self.testMethodPrefix) and callable(getattr(c, n)))

    def loadTestsFromTestCase(self, c):
        names = self.getTestCaseNames(c) or (["runTest"] if hasattr(c, "runTest") else [])
        return TestSuite(map(c, names))

    def loadTestsFromModule(self, m, *, pattern=None):
        s = TestSuite(self.loadTestsFromTestCase(getattr(m, n)) for n in dir(m) if isinstance(getattr(m, n), type)
                      and issubclass(getattr(m, n), TestCase) and getattr(m, n) not in (TestCase, FunctionTestCase, IsolatedAsyncioTestCase))
        f = getattr(m, "load_tests", None)
        return f(self, s, pattern) if f else s

    def loadTestsFromName(self, name, module=None):
        import importlib
        o, rest = module, name.split(".")
        if o is None:
            for k in range(len(rest), 0, -1):
                try:
                    o = importlib.import_module(".".join(rest[:k]))
                    rest = rest[k:]
                    break
                except ModuleNotFoundError:
                    if k == 1:
                        raise
        parent = None
        for n in rest:
            parent, o = o, getattr(o, n)
        if isinstance(o, type) and issubclass(o, TestCase):
            return self.loadTestsFromTestCase(o)
        if isinstance(parent, type) and issubclass(parent, TestCase):
            return TestSuite([parent(rest[-1])])
        if hasattr(o, "__dict__") and not callable(o):
            return self.loadTestsFromModule(o)
        r = o()
        return r if isinstance(r, TestSuite) else TestSuite([r])

    def loadTestsFromNames(self, names, module=None):
        return TestSuite(self.loadTestsFromName(n, module) for n in names)

    def discover(self, start_dir, pattern="test*.py", top_level_dir=None):
        import fnmatch
        import importlib
        import os
        top = os.path.abspath(top_level_dir or start_dir)
        if top not in _sys.path:
            _sys.path.insert(0, top)
        s = TestSuite()

        def walk(d):
            for n in sorted(os.listdir(d)):
                p = os.path.join(d, n)
                if os.path.isdir(p) and os.path.isfile(os.path.join(p, "__init__.py")):
                    walk(p)
                elif os.path.isfile(p) and fnmatch.fnmatch(n, pattern) and n[:-3].isidentifier():
                    mod = os.path.relpath(p, top)[:-3].replace(os.sep, ".")
                    try:
                        s.addTest(self.loadTestsFromModule(importlib.import_module(mod), pattern=pattern))
                    except SkipTest as e:
                        s.addTest(FunctionTestCase(skip(str(e))(lambda: None)))
                    except Exception:
                        text = _tb.format_exc()

                        def boom(self, text=text, mod=mod):
                            raise ImportError(f"Failed to import test module: {mod}\n{text}")
                        s.addTest(type("_FailedTest", (TestCase,), {mod: boom, "__module__": "unittest.loader"})(mod))
        walk(os.path.abspath(start_dir))
        return s


defaultTestLoader = TestLoader()


class TextTestRunner:
    resultclass = TextTestResult

    def __init__(self, stream=None, descriptions=True, verbosity=1, failfast=False, buffer=False, resultclass=None, warnings=None, **kw):
        self.stream, self.descriptions, self.verbosity, self.failfast = stream or _sys.stderr, descriptions, verbosity, failfast
        if resultclass is not None:
            self.resultclass = resultclass

    def run(self, test):
        w = self.stream.write
        r = self.resultclass(self.stream, self.descriptions, self.verbosity)
        r.failfast = self.failfast
        t = _time.perf_counter()
        r.startTestRun()
        test(r)
        r.stopTestRun()
        t = _time.perf_counter() - t
        if hasattr(r, "printErrors"):
            r.printErrors()
        w(f"{'-' * 70}\nRan {r.testsRun} test{'' if r.testsRun == 1 else 's'} in {t:.3f}s\n\n")
        ex = [f"{n}={len(x)}" for n, x in (("failures", r.failures), ("errors", r.errors), ("skipped", r.skipped), ("expected failures", r.expectedFailures),
                                           ("unexpected successes", r.unexpectedSuccesses)) if x]
        w((("OK" if r.testsRun or r.skipped else "NO TESTS RAN") if r.wasSuccessful() else "FAILED") + (f" ({', '.join(ex)})" if ex else "") + "\n")
        self.stream.flush() if hasattr(self.stream, "flush") else None
        return r


class TestProgram:
    def __init__(self, module="__main__", defaultTest=None, argv=None, testRunner=None, testLoader=defaultTestLoader, exit=True, verbosity=1,
                 failfast=False, **kw):
        import argparse
        argv = list(_sys.argv if argv is None else argv)
        p = argparse.ArgumentParser(prog="python -m unittest" if module is None else argv[0])
        p.add_argument("-v", "--verbose", dest="verbosity", action="store_const", const=2, default=verbosity)
        p.add_argument("-q", "--quiet", dest="verbosity", action="store_const", const=0)
        p.add_argument("-f", "--failfast", action="store_true", default=failfast)
        p.add_argument("-k", dest="patterns", action="append", default=[])
        discover = module is None and (len(argv) < 2 or argv[1] == "discover" or all(a.startswith("-") for a in argv[1:]))
        if discover:
            p.add_argument("-s", "--start-directory", dest="start", default=".")
            p.add_argument("-p", "--pattern", default="test*.py")
            p.add_argument("-t", "--top-level-directory", dest="top", default=None)
            o = p.parse_args(argv[2:] if argv[1:2] == ["discover"] else argv[1:])
            s = testLoader.discover(o.start, o.pattern, o.top)
        else:
            p.add_argument("tests", nargs="*")
            o = p.parse_args(argv[1:])
            m = _sys.modules[module] if isinstance(module, str) and module in _sys.modules else module
            names = o.tests or ([defaultTest] if isinstance(defaultTest, str) else defaultTest)
            if module is None:
                _sys.path.insert(0, "")
                names = [n[:-3].replace("/", ".") if n.endswith(".py") else n for n in names]
            s = testLoader.loadTestsFromNames(names, m) if names else testLoader.loadTestsFromModule(m)
        if o.patterns:
            import fnmatch
            pats = [x if "*" in x else f"*{x}*" for x in o.patterns]
            s = TestSuite(t for t in s._flat() if any(fnmatch.fnmatchcase(t.id(), x) for x in pats))
        runner = testRunner or TextTestRunner
        self.result = (runner(verbosity=o.verbosity, failfast=o.failfast) if isinstance(runner, type) else runner).run(s)
        if exit:
            _sys.exit(5 if self.result.testsRun == 0 and not self.result.skipped else not self.result.wasSuccessful())


main = TestProgram
