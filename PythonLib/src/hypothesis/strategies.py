"""Random value generators; small and boundary values come first."""
import functools as _ft


class SearchStrategy:
    def __init__(self, draw):
        self._draw = draw

    def example(self):
        import random
        return self._draw(random.Random(), 5)

    def map(self, f):
        return SearchStrategy(lambda r, n: f(self._draw(r, n)))

    def flatmap(self, f):
        return SearchStrategy(lambda r, n: f(self._draw(r, n))._draw(r, n))

    def filter(self, p):
        def draw(r, n):
            from hypothesis import reject
            for i in range(50):
                v = self._draw(r, n + i)
                if p(v):
                    return v
            reject()
        return SearchStrategy(draw)

    def __or__(self, o):
        return one_of(self, o)


def just(v): return SearchStrategy(lambda r, n: v)
def none(): return just(None)
def booleans(): return SearchStrategy(lambda r, n: bool(r.getrandbits(1)))
def sampled_from(xs):
    xs = list(xs)
    return SearchStrategy(lambda r, n: xs[n] if n < len(xs) and n < 3 else r.choice(xs))
def one_of(*s):
    s = s[0] if len(s) == 1 and isinstance(s[0], (list, tuple)) else s
    return SearchStrategy(lambda r, n: r.choice(s)._draw(r, n))


def integers(min_value=None, max_value=None):
    lo, hi = min_value, max_value
    if lo is not None and hi is not None and lo > hi:
        from hypothesis.errors import InvalidArgument
        raise InvalidArgument(f"Cannot have max_value={hi} < min_value={lo}")

    def draw(r, n):
        a = lo if lo is not None else (hi if hi is not None else 0) - (1 << r.choice((4, 8, 32, 64, 128)))
        b = hi if hi is not None else (lo if lo is not None else 0) + (1 << r.choice((4, 8, 32, 64, 128)))
        if n == 0 and lo is not None:
            return lo
        if n == 1 and hi is not None:
            return hi
        return min(b, a + r.randrange(16)) if n < 5 and lo is not None else r.randint(a, b)
    return SearchStrategy(draw)


def _only(what, options):
    if options:
        raise NotImplementedError(f"hypothesis (the replacement of LeanPython): {what} with {', '.join(options)}")


def floats(min_value=None, max_value=None, allow_nan=None, allow_infinity=None, width=64, **kw):
    _only("floats", [*kw] + ["width"] * (width != 64))
    a, b = -1e6 if min_value is None else min_value, 1e6 if max_value is None else max_value
    return SearchStrategy(lambda r, n: float(a) if n == 0 else float(b) if n == 1 else r.uniform(a, b))


def _size(r, n, lo, hi):
    return lo if n == 0 else r.randint(lo, min(hi, lo + 20) if hi is not None else lo + min(20, 2 + n))


def binary(min_size=0, max_size=None): return SearchStrategy(lambda r, n: r.randbytes(_size(r, n, min_size, max_size)))


def characters(min_codepoint=32, max_codepoint=0x2FF, **kw):
    _only("characters", [*kw])
    return SearchStrategy(lambda r, n: chr(r.randint(min_codepoint, max_codepoint)))


def text(alphabet=None, min_size=0, max_size=None):
    a = characters() if alphabet is None else alphabet if isinstance(alphabet, SearchStrategy) else sampled_from(alphabet)
    return SearchStrategy(lambda r, n: "".join(a._draw(r, 9) for _ in range(_size(r, n, min_size, max_size))))


def lists(elements, min_size=0, max_size=None, unique=False, unique_by=None):
    def draw(r, n):
        k = _size(r, n, min_size, max_size)
        out, seen = [], set()
        for _ in range(k * 20 if unique or unique_by else k):
            if len(out) == k:
                break
            v = elements._draw(r, r.randrange(12))
            if unique or unique_by:
                key = unique_by(v) if unique_by else v
                if key in seen:
                    continue
                seen.add(key)
            out.append(v)
        return out
    return SearchStrategy(draw)


def sets(e, min_size=0, max_size=None): return lists(e, min_size, max_size, unique=True).map(set)
def frozensets(e, min_size=0, max_size=None): return lists(e, min_size, max_size, unique=True).map(frozenset)
def tuples(*s): return SearchStrategy(lambda r, n: tuple(x._draw(r, r.randrange(12)) for x in s))
def dictionaries(k, v, min_size=0, max_size=None): return lists(tuples(k, v), min_size, max_size, unique_by=lambda p: p[0]).map(dict)
def fixed_dictionaries(m): return SearchStrategy(lambda r, n: {k: s._draw(r, n) for k, s in m.items()})
def builds(f, *a, **k): return SearchStrategy(lambda r, n: f(*[x._draw(r, r.randrange(12)) for x in a], **{q: x._draw(r, r.randrange(12)) for q, x in k.items()}))


def composite(f):
    @_ft.wraps(f)
    def g(*a, **k):
        return SearchStrategy(lambda r, n: f(lambda s: s._draw(r, n if n < 3 else r.randrange(20)), *a, **k))
    return g
