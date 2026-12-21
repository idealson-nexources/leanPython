"""Iterator building blocks."""
import operator as _op


class count:
    def __init__(self, start=0, step=1):
        self._n, self._s = start, step

    def __iter__(self):
        return self

    def __next__(self):
        n = self._n
        self._n = n + self._s
        return n

    def __repr__(self):
        return f"count({self._n!r})" if self._s == 1 else f"count({self._n!r}, {self._s!r})"


def cycle(iterable):
    saved = []
    for x in iterable:
        yield x
        saved.append(x)
    while saved:
        for x in saved:
            yield x


class repeat:
    def __init__(self, object, times=None):
        self._o = object
        self._n = None if times is None else max(times, 0)

    def __iter__(self):
        return self

    def __next__(self):
        if self._n is None:
            return self._o
        if self._n == 0:
            raise StopIteration
        self._n -= 1
        return self._o

    def __length_hint__(self):
        return self._n

    def __repr__(self):
        return f"repeat({self._o!r})" if self._n is None else f"repeat({self._o!r}, {self._n})"


class chain:
    def __init__(self, *iterables):
        self._it = _chain(iterables)

    @classmethod
    def from_iterable(cls, iterables):
        c = cls()
        c._it = _chain(iterables)
        return c

    def __iter__(self):
        return self

    def __next__(self):
        return next(self._it)


def _chain(its):
    for it in its:
        yield from it


def accumulate(iterable, func=None, *, initial=None):
    it = iter(iterable)
    if initial is None:
        try:
            total = next(it)
        except StopIteration:
            return
    else:
        total = initial
    yield total
    for x in it:
        total = total + x if func is None else func(total, x)
        yield total


def batched(iterable, n, *, strict=False):
    if n < 1:
        raise ValueError("n must be at least one")
    it = iter(iterable)
    while b := tuple(islice(it, n)):
        if strict and len(b) != n:
            raise ValueError("batched(): incomplete batch")
        yield b


def compress(data, selectors):
    return (d for d, s in zip(data, selectors) if s)


def dropwhile(predicate, iterable):
    it = iter(iterable)
    for x in it:
        if not predicate(x):
            yield x
            break
    yield from it


def takewhile(predicate, iterable):
    for x in iterable:
        if not predicate(x):
            break
        yield x


def filterfalse(predicate, iterable):
    for x in iterable:
        if not (predicate(x) if predicate is not None else x):
            yield x


class groupby:
    def __init__(self, iterable, key=None):
        self._it = iter(iterable)
        self._key = key or (lambda x: x)
        self._tgt = self._cur = self._val = _MISSING
        self._id = None

    def __iter__(self):
        return self

    def _advance(self):
        self._val = next(self._it)
        self._cur = self._key(self._val)

    def __next__(self):
        self._id = object()
        while self._cur is _MISSING or self._cur == self._tgt:
            self._advance()
        self._tgt = self._cur
        return self._cur, self._group(self._tgt, self._id)

    def _group(self, tgt, id_):
        while self._id is id_ and self._cur == tgt:
            yield self._val
            try:
                self._advance()
            except StopIteration:
                self._cur = _MISSING
                self._it = iter(())
                self._id = None
                return


_MISSING = type("_Missing", (), {"__eq__": lambda a, b: a is b, "__hash__": lambda a: 0})()


def islice(iterable, *args):
    s = slice(*args)
    start, stop, step = s.start or 0, s.stop, s.step or 1
    for v in (start, step) if stop is None else (start, stop, step):
        if not isinstance(v, int) or v < 0:
            raise ValueError("Indices for islice() must be None or an integer: 0 <= x <= sys.maxsize.")
    return _islice(iterable, start, stop, step)


def _islice(iterable, start, stop, step):
    it = iter(iterable)
    if stop is not None and stop <= start:
        for _ in range(stop):
            for _x in it:
                break
        return
    i = 0
    nxt = start
    while stop is None or i < stop:
        try:
            x = next(it)
        except StopIteration:
            return
        if i == nxt:
            yield x
            nxt += step
        i += 1


def pairwise(iterable):
    it = iter(iterable)
    try:
        a = next(it)
    except StopIteration:
        return
    for b in it:
        yield a, b
        a = b


def starmap(function, iterable):
    for args in iterable:
        yield function(*args)


def tee(iterable, n=2):
    it = iter(iterable)
    queues = [[] for _ in range(n)]

    def gen(i):
        pos = 0
        q = queues[i]
        while True:
            if pos == len(q):
                q.clear()
                pos = 0
                try:
                    x = next(it)
                except StopIteration:
                    return
                for o in queues:
                    o.append(x)
            yield q[pos]
            pos += 1
    return tuple(gen(i) for i in range(n))


def zip_longest(*iterables, fillvalue=None):
    its = [iter(i) for i in iterables]
    alive = len(its)
    if not alive:
        return
    done = [False] * alive
    while True:
        row = []
        for i, it in enumerate(its):
            if done[i]:
                row.append(fillvalue)
                continue
            try:
                row.append(next(it))
            except StopIteration:
                done[i] = True
                alive -= 1
                if not alive:
                    return
                row.append(fillvalue)
        yield tuple(row)


def product(*iterables, repeat=1):
    pools = [tuple(p) for p in iterables] * repeat
    n = len(pools)
    if not all(pools):
        return
    idx = [0] * n
    cur = [p[0] for p in pools]
    while True:
        yield tuple(cur)
        i = n - 1
        while i >= 0:
            idx[i] += 1
            if idx[i] < len(pools[i]):
                cur[i] = pools[i][idx[i]]
                break
            idx[i] = 0
            cur[i] = pools[i][0]
            i -= 1
        else:
            return


def permutations(iterable, r=None):
    pool = tuple(iterable)
    n = len(pool)
    r = n if r is None else r
    if r > n:
        return
    indices = list(range(n))
    cycles = list(range(n, n - r, -1))
    yield tuple(pool[i] for i in indices[:r])
    while n:
        for i in reversed(range(r)):
            cycles[i] -= 1
            if cycles[i] == 0:
                indices[i:] = indices[i + 1:] + indices[i:i + 1]
                cycles[i] = n - i
            else:
                j = cycles[i]
                indices[i], indices[-j] = indices[-j], indices[i]
                yield tuple(pool[i] for i in indices[:r])
                break
        else:
            return


def combinations(iterable, r):
    pool = tuple(iterable)
    n = len(pool)
    if r > n:
        return
    indices = list(range(r))
    yield tuple(pool[i] for i in indices)
    while True:
        for i in reversed(range(r)):
            if indices[i] != i + n - r:
                break
        else:
            return
        indices[i] += 1
        for j in range(i + 1, r):
            indices[j] = indices[j - 1] + 1
        yield tuple(pool[i] for i in indices)


def combinations_with_replacement(iterable, r):
    pool = tuple(iterable)
    n = len(pool)
    if not n and r:
        return
    indices = [0] * r
    yield tuple(pool[i] for i in indices)
    while True:
        for i in reversed(range(r)):
            if indices[i] != n - 1:
                break
        else:
            return
        indices[i:] = [indices[i] + 1] * (r - i)
        yield tuple(pool[i] for i in indices)
