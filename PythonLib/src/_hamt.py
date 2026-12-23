"""Hash array mapped trie, as `_PyContext_NewHamtForTests` returns it (after Python/hamt.c).

Contexts do not use it. A node is a tuple: (bitmap, children) with one child for each bit, in order; a child is a node,
(None, hash, key, value) for one key or (True, hash, items) for keys of equal hash.
"""


def _hash(key):
    h = hash(key) & 0xFFFFFFFFFFFFFFFF
    return (h ^ h >> 32) & 0xFFFFFFFF


def _same(a, b):
    return a is b or a == b


def _join(old, new, shift):
    """Node for two children of different hash."""
    i, j = old[1] >> shift & 31, new[1] >> shift & 31
    if i == j:
        return 1 << i, (_join(old, new, shift + 5),)
    return 1 << i | 1 << j, (old, new) if i < j else (new, old)


def _set(node, h, key, value, shift):
    """The new node, and whether the key is new."""
    if node[0] is None:
        if node[1] == h:
            if _same(key, node[2]):
                return (node, False) if node[3] is value else ((None, h, node[2], value), False)
            return (True, h, ((node[2], node[3]), (key, value))), True
        return _join(node, (None, h, key, value), shift), True
    if node[0] is True:
        if node[1] != h:
            return _join(node, (None, h, key, value), shift), True
        items = node[2]
        for i, (k, v) in enumerate(items):
            if _same(k, key):
                if v is value:
                    return node, False
                return (True, h, items[:i] + ((k, value),) + items[i + 1:]), False
        return (True, h, items + ((key, value),)), True
    bits, kids = node
    bit = 1 << (h >> shift & 31)
    i = (bits & bit - 1).bit_count()
    if not bits & bit:
        return (bits | bit, kids[:i] + ((None, h, key, value),) + kids[i:]), True
    kid, added = _set(kids[i], h, key, value, shift + 5)
    if kid is kids[i]:
        return node, False
    return (bits, kids[:i] + (kid,) + kids[i + 1:]), added


class _Absent(Exception):
    pass


def _delete(node, h, key, shift):
    """The new node, `None` when nothing is left; `_Absent` without the key."""
    if node[0] is None:
        if node[1] == h and _same(key, node[2]):
            return None
        raise _Absent
    if node[0] is True:
        if node[1] == h:
            items = node[2]
            for i, (k, v) in enumerate(items):
                if _same(k, key):
                    items = items[:i] + items[i + 1:]
                    return (None, h, *items[0]) if len(items) == 1 else (True, h, items)
        raise _Absent
    bits, kids = node
    bit = 1 << (h >> shift & 31)
    if not bits & bit:
        raise _Absent
    i = (bits & bit - 1).bit_count()
    kid = _delete(kids[i], h, key, shift + 5)
    if kid is None:
        bits &= ~bit
        kids = kids[:i] + kids[i + 1:]
    else:
        kids = kids[:i] + (kid,) + kids[i + 1:]
    # a single key moves up, but for the root
    if shift and len(kids) == 1 and (kids[0][0] is None or kids[0][0] is True):
        return kids[0]
    return bits, kids


def _walk(node):
    if node[0] is None:
        yield node[2], node[3]
    elif node[0] is True:
        yield from node[2]
    else:
        for kid in node[1]:
            yield from _walk(kid)


class _Iter:
    """An iterator, whose length is always that of the map."""
    __slots__ = '_map', '_it'
    __module__ = 'builtins'

    def __len__(self, /):
        return self._map._count

    def __iter__(self, /):
        return self

    def __next__(self, /):
        return next(self._it)


class items(_Iter):
    __slots__ = ()
    __module__ = 'builtins'

    def __init__(self, map):
        self._map = map
        self._it = _walk(map._root)


class keys(_Iter):
    __slots__ = ()
    __module__ = 'builtins'

    def __init__(self, map):
        self._map = map
        self._it = (k for k, _ in _walk(map._root))


class values(_Iter):
    __slots__ = ()
    __module__ = 'builtins'

    def __init__(self, map):
        self._map = map
        self._it = (v for _, v in _walk(map._root))


_missing = object()
_empty = 0, ()


class hamt:
    __slots__ = '_root', '_count', '__weakref__'
    __module__ = 'builtins'
    __hash__ = None

    def __new__(cls):
        self = object.__new__(cls)
        self._root = _empty
        self._count = 0
        return self

    def _find(self, key):
        node = self._root
        h = _hash(key)
        shift = 0
        while node[0] is not None and node[0] is not True:
            bits, kids = node
            bit = 1 << (h >> shift & 31)
            if not bits & bit:
                return _missing
            node = kids[(bits & bit - 1).bit_count()]
            shift += 5
        if node[1] != h:
            return _missing
        for k, v in ((node[2:],) if node[0] is None else node[2]):
            if _same(key, k):
                return v
        return _missing

    def set(self, key, value, /):
        root, added = _set(self._root, _hash(key), key, value, 0)
        if root is self._root:
            return self
        new = hamt()
        new._root = root
        new._count = self._count + added
        return new

    def get(self, key, default=None, /):
        value = self._find(key)
        return default if value is _missing else value

    def delete(self, key, /):
        h = _hash(key)
        try:
            root = _delete(self._root, h, key, 0)
        except _Absent:
            return self
        new = hamt()
        new._root = root
        new._count = self._count - 1
        return new

    def items(self, /):
        return items(self)

    def keys(self, /):
        return keys(self)

    def values(self, /):
        return values(self)

    def __iter__(self, /):
        return keys(self)

    def __len__(self, /):
        return self._count

    def __contains__(self, key, /):
        return self._find(key) is not _missing

    def __getitem__(self, key, /):
        value = self._find(key)
        if value is _missing:
            raise KeyError(key)
        return value

    def __eq__(self, other, /):
        if type(other) is not hamt:
            return NotImplemented
        if self is other:
            return True
        if self._count != other._count:
            return False
        for k, v in _walk(self._root):
            w = other._find(k)
            if w is _missing or not _same(v, w):
                return False
        return True
