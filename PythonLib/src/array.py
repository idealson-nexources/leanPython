"""`array.array` over a checked list."""
import struct as _struct
import sys as _sys

typecodes = "bBuhHiIlLqQfd"
_size = {"b": 1, "B": 1, "u": 4, "h": 2, "H": 2, "i": 4, "I": 4, "l": 8, "L": 8, "q": 8, "Q": 8, "f": 4, "d": 8}
_names = {"b": "signed char", "B": "unsigned byte integer", "h": "short integer", "H": "unsigned short"}


class array:
    __slots__ = ("typecode", "_a", "__weakref__")
    __hash__ = None

    def __init__(self, typecode, initializer=()):
        if typecode not in _size:
            raise ValueError("bad typecode (must be b, B, u, h, H, i, I, l, L, q, Q, f or d)")
        self.typecode, self._a = typecode, []
        if isinstance(initializer, (bytes, bytearray)):
            self.frombytes(initializer)
        else:
            if isinstance(initializer, str) and typecode != "u":
                raise TypeError(f"cannot use a str to initialize an array with typecode '{typecode}'")
            self.extend(initializer)

    itemsize = property(lambda s: _size[s.typecode])

    def _ck(self, v):
        t = self.typecode
        if t == "u":
            if not isinstance(v, str) or len(v) != 1:
                raise TypeError("array item must be a unicode character, not " + type(v).__name__)
            return v
        if t == "d":
            if not isinstance(v, (int, float)):
                raise TypeError(f"must be real number, not {type(v).__name__}")
            return float(v)
        if t == "f":
            return _struct.unpack("f", _struct.pack("f", v))[0]
        if not hasattr(v, "__index__"):
            raise TypeError(f"'{type(v).__name__}' object cannot be interpreted as an integer")
        v = v.__index__()
        b = 8 * _size[t]
        lo, hi = (0, (1 << b) - 1) if t.isupper() else (-(1 << b - 1), (1 << b - 1) - 1)
        if not lo <= v <= hi:
            n = _names.get(t)
            raise OverflowError(f"{n} is {'less than minimum' if v < lo else 'greater than maximum'}" if n else "Python int too large to convert to C " + t)
        return v

    def _new(self, a):
        r = array(self.typecode)
        r._a = a
        return r

    def append(self, v):
        self._a.append(self._ck(v))

    def extend(self, it):
        if isinstance(it, array):
            if it.typecode != self.typecode:
                raise TypeError("can only extend with array of same kind")
            self._a.extend(it._a)
        else:
            self._a.extend([self._ck(v) for v in it])

    fromlist = extend

    def insert(self, i, v):
        self._a.insert(i, self._ck(v))

    def pop(self, i=-1):
        if not self._a:
            raise IndexError("pop from empty array")
        return self._a.pop(i)

    def remove(self, v):
        if v not in self._a:
            raise ValueError("array.remove(x): x not in array")
        self._a.remove(v)

    def index(self, v, *r):
        if v not in self._a:
            raise ValueError("array.index(x): x not in array")
        return self._a.index(v, *r)

    count = lambda s, v: s._a.count(v)
    reverse = lambda s: s._a.reverse()
    tolist = lambda s: list(s._a)
    buffer_info = lambda s: (id(s._a), len(s._a))
    tounicode = lambda s: "".join(s._a)

    def tobytes(self):
        if self.typecode == "u":
            return "".join(self._a).encode("utf-32-le")
        return _struct.pack(f"={len(self._a)}{self.typecode.translate({108: 'q', 76: 'Q'})}", *self._a)

    __bytes__ = tobytes

    def frombytes(self, b):
        b = bytes(b)
        if len(b) % self.itemsize:
            raise ValueError("bytes length not a multiple of item size")
        self._a.extend(b.decode("utf-32-le") if self.typecode == "u" else
                       _struct.unpack(f"={len(b) // self.itemsize}{self.typecode.translate({108: 'q', 76: 'Q'})}", b))

    def tofile(self, f):
        f.write(self.tobytes())

    def fromfile(self, f, n):
        b = f.read(n * self.itemsize)
        self.frombytes(b[:len(b) // self.itemsize * self.itemsize])
        if len(b) < n * self.itemsize:
            raise EOFError("read() didn't return enough bytes")

    def byteswap(self):
        k = self.itemsize
        b = self.tobytes()
        self._a.clear()
        self.frombytes(b"".join(b[i:i + k][::-1] for i in range(0, len(b), k)))

    def __len__(self):
        return len(self._a)

    def __iter__(self):
        return iter(self._a)

    def __contains__(self, v):
        return v in self._a

    def __getitem__(self, i):
        if isinstance(i, slice):
            return self._new(self._a[i])
        try:
            return self._a[i]
        except IndexError:
            raise IndexError("array index out of range") from None

    def __setitem__(self, i, v):
        if isinstance(i, slice):
            if not isinstance(v, array):
                raise TypeError(f"can only assign array (not \"{type(v).__name__}\") to array slice")
            self._a[i] = v._a
            return
        v = self._ck(v)
        try:
            self._a[i] = v
        except IndexError:
            raise IndexError("array assignment index out of range") from None

    def __delitem__(self, i):
        del self._a[i]

    def __add__(self, o):
        if not isinstance(o, array):
            raise TypeError(f'can only append array (not "{type(o).__name__}") to array')
        return self._new(self._a + o._a)

    def __iadd__(self, o):
        self.extend(o)
        return self

    def __mul__(self, n):
        return self._new(self._a * n)

    __rmul__ = __mul__
    __copy__ = lambda s: s._new(list(s._a))
    __deepcopy__ = lambda s, m: s._new(list(s._a))

    def _cmp(n):
        f = getattr(list, n)
        return lambda s, o: f(s._a, o._a) if isinstance(o, array) else NotImplemented

    __eq__, __ne__, __lt__, __le__, __gt__, __ge__ = map(_cmp, ("__eq__", "__ne__", "__lt__", "__le__", "__gt__", "__ge__"))
    del _cmp

    def __repr__(self):
        if not self._a:
            return f"array('{self.typecode}')"
        return f"array('{self.typecode}', {''.join(self._a) if self.typecode == 'u' else self._a!r})"


ArrayType = array
