"""Property-based testing by random generation (no shrinking); seeded per test, so runs are reproducible. Values are other ones than those that
hypothesis tries, and the strategies give fewer kinds of them (no infinities or NaN from `floats`, no surrogates or rare characters from `text`)."""
import functools as _ft
import inspect as _in
import random as _random
from hypothesis import strategies


class _Rejected(Exception): pass


def reject(): raise _Rejected
def assume(c):
    if not c:
        raise _Rejected
    return True
def note(v): pass
def event(v, payload=""): pass


class HealthCheck:
    too_slow = data_too_large = filter_too_much = function_scoped_fixture = large_base_example = differing_executors = "check"

    @classmethod
    def all(cls):
        return []


class settings:
    _profiles, _cur = {}, {"max_examples": 100}

    def __init__(self, parent=None, **kw):
        self._kw = kw

    def __call__(self, f):
        f._hyp_settings = self._kw
        return f

    @classmethod
    def register_profile(cls, name, parent=None, **kw): cls._profiles[name] = kw
    @classmethod
    def load_profile(cls, name): cls._cur = {**cls._cur, **cls._profiles[name]}


def example(*a, **k):
    def dec(f):
        f._hyp_examples = [(a, k)] + getattr(f, "_hyp_examples", [])
        return f
    return dec


def given(*sa, **sk):
    def dec(f):
        names = [n for n in f.__code__.co_varnames[:f.__code__.co_argcount]]
        strat = {**dict(zip(names[len(names) - len(sa):], sa)), **sk}

        @_ft.wraps(f)
        def w(*a, **k):
            for ea, ek in getattr(w, "_hyp_examples", []):
                f(*a, **k, **dict(zip(strat, ea)), **ek)
            cfg = {**settings._cur, **getattr(w, "_hyp_settings", {})}
            r = _random.Random(f"{f.__module__}.{f.__qualname__}")
            done = tries = 0
            while done < cfg["max_examples"] and tries < 10 * cfg["max_examples"]:
                tries += 1
                kw = {}
                try:
                    kw = {n: s._draw(r, done) for n, s in strat.items()}
                    f(*a, **k, **kw)
                except _Rejected:
                    pass
                except BaseException as e:
                    e.add_note(f"Falsifying example: {f.__name__}({', '.join(f'{n}={v!r}' for n, v in kw.items())})")
                    raise
                done += 1
        w.hypothesis = tuple(strat)
        return w
    return dec
