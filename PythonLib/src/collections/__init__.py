"""Container datatypes."""
import sys as _sys
import heapq as _heapq
from collections.abc import MutableMapping, MutableSequence, Mapping
from itertools import chain as _chain, repeat as _repeat, starmap as _starmap
from _tools import isidentifier as _isid
import keyword as _kw


class defaultdict(dict):
    def __init__(self, default_factory=None, /, *args, **kw):
        if default_factory is not None and not callable(default_factory):
            raise TypeError("first argument must be callable or None")
        super().__init__(*args, **kw)
        self.default_factory = default_factory

    def __missing__(self, key):
        f = self.default_factory
        if f is None:
            raise KeyError(key)
        v = f()
        self[key] = v
        return v

    def __repr__(self):
        return f"{type(self).__name__}({self.default_factory!r}, {dict.__repr__(self)})"

    def copy(self):
        return type(self)(self.default_factory, self)
    __copy__ = copy

    def __or__(self, other):
        if not isinstance(other, dict):
            return NotImplemented
        new = defaultdict(self.default_factory, self)
        new.update(other)
        return new


class OrderedDict(dict):
    def __repr__(self):
        return f"{type(self).__name__}({dict.__repr__(self) if self else ''})"

    def move_to_end(self, key, last=True):
        v = self[key]
        if last:
            del self[key]
            self[key] = v
        else:
            items = [(k, x) for k, x in self.items() if k != key]
            self.clear()
            self[key] = v
            for k, x in items:
                self[k] = x

    def popitem(self, last=True):
        if not self:
            raise KeyError("dictionary is empty")
        k = next(reversed(self)) if last else next(iter(self))
        return k, self.pop(k)

    def __eq__(self, other):
        if isinstance(other, OrderedDict):
            return dict.__eq__(self, other) and list(self) == list(other)
        return dict.__eq__(self, other)

    def __ne__(self, other):
        return not self == other

    def copy(self):
        return type(self)(self)
    __copy__ = copy

    def __or__(self, other):
        if not isinstance(other, dict):
            return NotImplemented
        new = type(self)(self)
        new.update(other)
        return new


class Counter(dict):
    def __init__(self, iterable=None, /, **kw):
        super().__init__()
        self.update(iterable, **kw)

    def __missing__(self, key):
        return 0

    def total(self):
        return sum(self.values())

    def most_common(self, n=None):
        items = sorted(self.items(), key=lambda t: t[1], reverse=True)
        return items if n is None else items[:n]

    def elements(self):
        return _chain.from_iterable(_starmap(_repeat, self.items()))

    @classmethod
    def fromkeys(cls, iterable, v=None):
        raise NotImplementedError("Counter.fromkeys() is undefined.  Use Counter(iterable) instead.")

    def update(self, iterable=None, /, **kw):
        if iterable is not None:
            if isinstance(iterable, Mapping):
                for k, n in iterable.items():
                    self[k] = self.get(k, 0) + n
            else:
                for k in iterable:
                    self[k] = self.get(k, 0) + 1
        if kw:
            self.update(kw)

    def subtract(self, iterable=None, /, **kw):
        if iterable is not None:
            if isinstance(iterable, Mapping):
                for k, n in iterable.items():
                    self[k] = self.get(k, 0) - n
            else:
                for k in iterable:
                    self[k] = self.get(k, 0) - 1
        if kw:
            self.subtract(kw)

    def copy(self):
        return type(self)(self)
    __copy__ = copy

    def __delitem__(self, key):
        if key in self:
            super().__delitem__(key)

    def __repr__(self):
        if not self:
            return f"{type(self).__name__}()"
        try:
            d = dict(self.most_common())
        except TypeError:
            d = dict(self)
        return f"{type(self).__name__}({d!r})"

    def __eq__(self, other):
        if not isinstance(other, Counter):
            return NotImplemented
        return all(self[e] == other[e] for c in (self, other) for e in c)

    def __ne__(self, other):
        if not isinstance(other, Counter):
            return NotImplemented
        return not self == other

    def __le__(self, other):
        if not isinstance(other, Counter):
            return NotImplemented
        return all(self[e] <= other[e] for c in (self, other) for e in c)

    def __lt__(self, other):
        return self <= other and self != other

    def __ge__(self, other):
        return other <= self

    def __gt__(self, other):
        return other < self

    def _keep(self):
        r = Counter()
        for k, n in self.items():
            if n > 0:
                r[k] = n
        return r

    def __add__(self, other):
        if not isinstance(other, Counter):
            return NotImplemented
        r = Counter(self)
        r.update(other)
        return r._keep()

    def __sub__(self, other):
        if not isinstance(other, Counter):
            return NotImplemented
        r = Counter(self)
        r.subtract(other)
        return r._keep()

    def __or__(self, other):
        if not isinstance(other, Counter):
            return NotImplemented
        r = Counter()
        for k in _chain(self, (k for k in other if k not in self)):
            n = max(self[k], other[k])
            if n > 0:
                r[k] = n
        return r

    def __and__(self, other):
        if not isinstance(other, Counter):
            return NotImplemented
        r = Counter()
        for k, n in self.items():
            n = min(n, other[k])
            if n > 0:
                r[k] = n
        return r

    def __pos__(self):
        return self._keep()

    def __neg__(self):
        r = Counter()
        r.subtract(self)
        return r._keep()

    def _inplace(self, r):
        self.clear()
        for k, v in r.items():
            self[k] = v
        return self

    def __iadd__(self, other):
        return self._inplace(self + other)

    def __isub__(self, other):
        return self._inplace(self - other)

    def __ior__(self, other):
        return self._inplace(self | other)

    def __iand__(self, other):
        return self._inplace(self & other)


class deque:
    """Double-ended queue over a dict of consecutive integer positions."""
    __hash__ = None

    def __init__(self, iterable=(), maxlen=None):
        if maxlen is not None and maxlen < 0:
            raise ValueError("maxlen must be non-negative")
        self._d = {}
        self._l = 0
        self._r = 0
        self.maxlen = maxlen
        self.extend(iterable)

    def append(self, x):
        self._d[self._r] = x
        self._r += 1
        if self.maxlen is not None and self._r - self._l > self.maxlen:
            self.popleft()

    def appendleft(self, x):
        self._l -= 1
        self._d[self._l] = x
        if self.maxlen is not None and self._r - self._l > self.maxlen:
            self.pop()

    def pop(self):
        if self._l == self._r:
            raise IndexError("pop from an empty deque")
        self._r -= 1
        return self._d.pop(self._r)

    def popleft(self):
        if self._l == self._r:
            raise IndexError("pop from an empty deque")
        x = self._d.pop(self._l)
        self._l += 1
        return x

    def extend(self, it):
        if it is self:
            it = list(it)
        for x in it:
            self.append(x)

    def extendleft(self, it):
        if it is self:
            it = list(it)
        for x in it:
            self.appendleft(x)

    def clear(self):
        self._d = {}
        self._l = self._r = 0

    def copy(self):
        return type(self)(self, self.maxlen)
    __copy__ = copy

    def _pos(self, i):
        n = self._r - self._l
        if i < 0:
            i += n
        if not 0 <= i < n:
            raise IndexError("deque index out of range")
        return self._l + i

    def __getitem__(self, i):
        return self._d[self._pos(i)]

    def __setitem__(self, i, v):
        self._d[self._pos(i)] = v

    def _reset(self, items):
        self.clear()
        self.extend(items)

    def __delitem__(self, i):
        self._pos(i)
        l = list(self)
        del l[i]
        self._reset(l)

    def insert(self, i, x):
        if self.maxlen is not None and len(self) >= self.maxlen:
            raise IndexError("deque already at its maximum size")
        l = list(self)
        l.insert(i, x)
        self._reset(l)

    def remove(self, x):
        l = list(self)
        if x not in l:
            raise ValueError("deque.remove(x): x not in deque")
        l.remove(x)
        self._reset(l)

    def reverse(self):
        self._reset(list(self)[::-1])

    def rotate(self, n=1):
        k = len(self)
        if k > 1:
            n %= k
            for _ in range(n):
                self.appendleft(self.pop())

    def count(self, x):
        return list(self).count(x)

    def index(self, x, *a):
        try:
            return list(self).index(x, *a)
        except ValueError:
            raise ValueError(f"{x!r} is not in deque") from None

    def __len__(self):
        return self._r - self._l

    def __iter__(self):
        l, r = self._l, self._r
        for i in range(l, r):
            if self._l != l or self._r != r:
                raise RuntimeError("deque mutated during iteration")
            yield self._d[i]

    def __reversed__(self):
        for i in range(self._r - 1, self._l - 1, -1):
            yield self._d[i]

    def __contains__(self, x):
        return any(x is y or x == y for y in self)

    def __repr__(self):
        m = "" if self.maxlen is None else f", maxlen={self.maxlen}"
        return f"{type(self).__name__}({list(self)!r}{m})"

    def _cmp(self, o, f):
        return f(list(self), list(o)) if isinstance(o, deque) else NotImplemented

    def __eq__(self, o):
        return self._cmp(o, lambda a, b: a == b)

    def __lt__(self, o):
        return self._cmp(o, lambda a, b: a < b)

    def __le__(self, o):
        return self._cmp(o, lambda a, b: a <= b)

    def __gt__(self, o):
        return self._cmp(o, lambda a, b: a > b)

    def __ge__(self, o):
        return self._cmp(o, lambda a, b: a >= b)

    def __add__(self, o):
        r = self.copy()
        r.extend(o)
        return r

    def __iadd__(self, o):
        self.extend(o)
        return self

    def __mul__(self, n):
        return type(self)(list(self) * n, self.maxlen)
    __rmul__ = __mul__

    def __class_getitem__(cls, item):
        from types import GenericAlias
        return GenericAlias(cls, item)


MutableSequence.register(deque)


def _field_getter(i, name):
    p = property(lambda self: tuple.__getitem__(self, i))
    return p


def namedtuple(typename, field_names, *, rename=False, defaults=None, module=None):
    if isinstance(field_names, str):
        field_names = field_names.replace(",", " ").split()
    field_names = list(map(str, field_names))
    typename = str(typename)
    if rename:
        seen = set()
        for i, n in enumerate(field_names):
            if not _isid(n) or _kw.iskeyword(n) or n.startswith("_") or n in seen:
                field_names[i] = f"_{i}"
            seen.add(n)
    seen = set()
    for n in [typename] + field_names:
        if not _isid(n):
            raise ValueError(f"Type names and field names must be valid identifiers: {n!r}")
        if _kw.iskeyword(n):
            raise ValueError(f"Type names and field names cannot be a keyword: {n!r}")
    for n in field_names:
        if n.startswith("_") and not rename:
            raise ValueError(f"Field names cannot start with an underscore: {n!r}")
        if n in seen:
            raise ValueError(f"Encountered duplicate field name: {n!r}")
        seen.add(n)
    fields = tuple(field_names)
    nf = len(fields)
    defaults = tuple(defaults) if defaults is not None else ()
    if len(defaults) > nf:
        raise TypeError("Got more default values than field names")
    field_defaults = dict(zip(fields[nf - len(defaults):], defaults))

    def __new__(cls, *args, **kw):
        if len(args) == nf and not kw:
            return tuple.__new__(cls, args)
        if len(args) > nf:
            raise TypeError(f"{typename}.__new__() takes {nf + 1} positional arguments but {len(args) + 1} were given")
        vals = list(args)
        for n in fields[len(args):]:
            if n in kw:
                vals.append(kw.pop(n))
            elif n in field_defaults:
                vals.append(field_defaults[n])
            else:
                missing = [m for m in fields[len(args):] if m not in kw and m not in field_defaults]
                names = " and ".join([", ".join(map(repr, missing[:-1])), repr(missing[-1])]) if len(missing) > 1 else repr(missing[0])
                raise TypeError(f"{typename}.__new__() missing {len(missing)} required positional argument{'s' if len(missing) > 1 else ''}: {names}")
        for k in kw:
            if k in fields:
                raise TypeError(f"{typename}.__new__() got multiple values for argument '{k}'")
            raise TypeError(f"{typename}.__new__() got an unexpected keyword argument '{k}'")
        return tuple.__new__(cls, vals)

    def _make(cls, iterable):
        r = tuple.__new__(cls, iterable)
        if len(r) != nf:
            raise TypeError(f"Expected {nf} arguments, got {len(r)}")
        return r

    def _replace(self, /, **kw):
        r = self._make(kw.pop(n, v) for n, v in zip(fields, self))
        if kw:
            raise ValueError(f"Got unexpected field names: {list(kw)!r}")
        return r

    def __repr__(self):
        return type(self).__name__ + "(" + ", ".join(f"{n}={v!r}" for n, v in zip(fields, self)) + ")"

    ns = {"__slots__": (), "_fields": fields, "_field_defaults": field_defaults, "__match_args__": fields, "__doc__": f"{typename}({', '.join(fields)})",
          "__new__": __new__, "_make": classmethod(_make), "_replace": _replace, "__replace__": _replace, "__repr__": __repr__,
          "_asdict": lambda self: dict(zip(fields, self)), "__getnewargs__": lambda self: tuple(self),
          "__module__": module if module is not None else _sys._caller_module()}
    for i, n in enumerate(fields):
        ns[n] = _field_getter(i, n)
    return type(typename, (tuple,), ns)


class ChainMap(MutableMapping):
    def __init__(self, *maps):
        self.maps = list(maps) or [{}]

    def __missing__(self, key):
        raise KeyError(key)

    def __getitem__(self, key):
        for m in self.maps:
            try:
                return m[key]
            except KeyError:
                pass
        return self.__missing__(key)

    def get(self, key, default=None):
        return self[key] if key in self else default

    def __len__(self):
        return len(set().union(*self.maps))

    def __iter__(self):
        d = {}
        for m in map(dict.fromkeys, reversed(self.maps)):
            d |= m
        return iter(d)

    def __contains__(self, key):
        return any(key in m for m in self.maps)

    def __bool__(self):
        return any(self.maps)

    def __repr__(self):
        return f"{type(self).__name__}({', '.join(map(repr, self.maps))})"

    def copy(self):
        return type(self)(self.maps[0].copy(), *self.maps[1:])

    def new_child(self, m=None, **kw):
        if m is None:
            m = kw
        elif kw:
            m.update(kw)
        return type(self)(m, *self.maps)

    @property
    def parents(self):
        return type(self)(*self.maps[1:])

    def __setitem__(self, key, value):
        self.maps[0][key] = value

    def __delitem__(self, key):
        try:
            del self.maps[0][key]
        except KeyError:
            raise KeyError(f"Key not found in the first mapping: {key!r}") from None


class UserDict(MutableMapping):
    def __init__(self, dict=None, /, **kw):
        self.data = {}
        if dict is not None:
            self.update(dict)
        if kw:
            self.update(kw)

    def __len__(self):
        return len(self.data)

    def __getitem__(self, key):
        if key in self.data:
            return self.data[key]
        if hasattr(type(self), "__missing__"):
            return type(self).__missing__(self, key)
        raise KeyError(key)

    def __setitem__(self, key, item):
        self.data[key] = item

    def __delitem__(self, key):
        del self.data[key]

    def __iter__(self):
        return iter(self.data)

    def __contains__(self, key):
        return key in self.data

    def __repr__(self):
        return repr(self.data)

    def copy(self):
        return type(self)(self.data)


class UserList(MutableSequence):
    def __init__(self, initlist=None):
        self.data = list(initlist) if initlist is not None else []

    def __repr__(self):
        return repr(self.data)

    def __eq__(self, o):
        return self.data == (o.data if isinstance(o, UserList) else o)

    def __len__(self):
        return len(self.data)

    def __getitem__(self, i):
        return type(self)(self.data[i]) if isinstance(i, slice) else self.data[i]

    def __setitem__(self, i, v):
        self.data[i] = v

    def __delitem__(self, i):
        del self.data[i]

    def insert(self, i, v):
        self.data.insert(i, v)

    def __add__(self, o):
        return type(self)(self.data + list(o))

    def sort(self, /, *a, **k):
        self.data.sort(*a, **k)


class UserString:
    def __init__(self, seq):
        self.data = str(seq)

    def __str__(self):
        return self.data

    def __repr__(self):
        return repr(self.data)

    def __len__(self):
        return len(self.data)

    def __getitem__(self, i):
        return type(self)(self.data[i])

    def __eq__(self, o):
        return self.data == str(o)

    def __hash__(self):
        return hash(self.data)

    def __getattr__(self, n):
        return getattr(self.data, n)
