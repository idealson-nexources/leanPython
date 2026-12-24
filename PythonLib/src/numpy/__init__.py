"""Subset of NumPy 2: arrays of integers, booleans and 64-bit floats over Python lists, with NumPy's types, overflow and views.

What is here gives NumPy's results (`tests/numpy_subset.py` compares them); what is not raises, `NotImplementedError` where NumPy would have an
answer. Known differences: elements of boolean arrays are Python's `bool`, integer scalars are also instances of `int`, a dtype is the scalar type
itself, products of float matrices may differ in the last digit, and warnings (overflow, division by zero) are not given."""
import builtins as _b
import math as _math
import operator as _op
import _tools

__version__ = "2.0.0"

_min, _max, _sum, _any, _all, _abs, _list = _b.min, _b.max, _b.sum, _b.any, _b.all, _b.abs, _b.list


class generic:
    pass


class AxisError(ValueError, IndexError):
    pass


def _out_of_bounds(t, v):
    if t is int64:
        return OverflowError("Python int too large to convert to C long")
    return OverflowError(f"Python integer {v} out of bounds for {t.__name__}")


def _wrapper(bits, signed):
    if signed:
        h, m = 1 << (bits - 1), (1 << bits) - 1
        lo = -h
        return lambda x: x if lo <= x < h else ((x + h) & m) - h
    m = (1 << bits) - 1
    return lambda x: x & m


_arith = ("add", "sub", "mul", "floordiv", "mod", "and", "or", "xor", "lshift", "rshift")


def _general(n, swap=False):
    def op(a, b):
        return _binary(n, b, a) if swap else _binary(n, a, b)
    return op


def _divmods(ns):
    ns["__divmod__"] = lambda a, b: _pair(_binary("floordiv", a, b), _binary("mod", a, b))
    ns["__rdivmod__"] = lambda a, b: _pair(_binary("floordiv", b, a), _binary("mod", b, a))


def _pair(q, r):
    return q if q is NotImplemented else (q, r)


def _int(name, bits, signed):
    w = _wrapper(bits, signed)

    def __new__(cls, v=0):
        if type(v) is int and lo <= v < hi:
            return int.__new__(cls, v)
        return int.__new__(cls, _item(cls, int(v) if isinstance(v, str) else v))
    lo, hi = (-1 << bits - 1, 1 << bits - 1) if signed else (0, 1 << bits)
    ns = {"__new__": __new__, "_wrap": staticmethod(w), "itemsize": bits // 8, "_bits": bits if signed else -bits, "_lo": lo, "_hi": hi,
          "item": lambda self: int(self), "__hash__": int.__hash__, "__reduce__": lambda self: (type(self), (int(self),)),
          "__repr__": lambda self: f"np.{name}({int(self)})", "__str__": lambda self: str(int(self)),
          "__neg__": lambda self: cls(w(-int(self))), "__pos__": lambda self: self, "__abs__": lambda self: cls(w(_abs(int(self)))),
          "__invert__": lambda self: cls(w(~int(self))), "__round__": lambda self, n=None: int(self) if n is None else cls(w(round(int(self), n)))}
    for n in _arith:
        ns[f"__{n}__"] = _tools.np_scalar_op(_general(n), n, bits, signed, False)
        ns[f"__r{n}__"] = _tools.np_scalar_op(_general(n, True), n, bits, signed, True)
    for n in ("truediv", "pow"):
        ns[f"__{n}__"], ns[f"__r{n}__"] = _general(n), _general(n, True)
    _divmods(ns)
    for n in ("eq", "ne", "lt", "le", "gt", "ge"):
        ns[f"__{n}__"] = _tools.np_scalar_cmp(n)
    cls = type(name, (int, generic), ns)
    return cls


int8, int16, int32, int64 = (_int(f"int{b}", b, True) for b in (8, 16, 32, 64))
uint8, uint16, uint32, uint64 = (_int(f"uint{b}", b, False) for b in (8, 16, 32, 64))
intp = int_ = int64
uint = uint64


class float64(float, generic):
    itemsize = 8

    def item(self):
        return float(self)

    def __reduce__(self):
        return float64, (float(self),)

    def __repr__(self):
        return f"np.float64({float(self)!r})"

    def __str__(self):
        return float.__repr__(self)

    def __neg__(self):
        return float64(-float(self))

    def __pos__(self):
        return self

    def __abs__(self):
        return float64(_abs(float(self)))


for _n in ("add", "sub", "mul", "truediv", "floordiv", "mod", "pow"):
    setattr(float64, f"__{_n}__", _general(_n))
    setattr(float64, f"__r{_n}__", _general(_n, True))
_ns = {}
_divmods(_ns)
for _n, _f in _ns.items():
    setattr(float64, _n, _f)


class bool_(generic):
    itemsize = 1

    def __new__(cls, v=False):
        return _item(bool_, v)


_types = (bool_, int8, int16, int32, int64, uint8, uint16, uint32, uint64, float64)
_scalars = frozenset(_types)
_ints = frozenset(_types[1:-1])
_by_bits = {t._bits: t for t in _ints}
_names = {t.__name__.rstrip("_"): t for t in _types} | {"int": int64, "float": float64, "uint": uint64, "?": bool_, "d": float64, "f8": float64} | {
    f"{c}{t.itemsize}": t for t in _ints for c in t.__name__[0]}
_names |= {"<" + k: t for k, t in _names.items() if k[-1] in "1248" and len(k) == 2}


class dtype:
    def __new__(cls, t):
        return _dt(t)


def _dt(t):
    if t in _scalars:
        return t
    if t is None or t is float:
        return float64
    if t is int:
        return int64
    if t is bool:
        return bool_
    if isinstance(t, str) and t in _names:
        return _names[t]
    raise NotImplementedError(f"data type {t!r}")


def _promote(a, b):
    """The type of a result, for operands of two types."""
    if a is b or b is bool_:
        return a
    if a is bool_:
        return b
    if a is float64 or b is float64:
        return float64
    x, y = a._bits, b._bits
    if (x > 0) == (y > 0):
        return a if _abs(x) >= _abs(y) else b
    s, u = (x, -y) if x > 0 else (y, -x)
    return _by_bits[s if s > u else 2 * u] if u < 64 else float64


def _kind(t):
    return 0 if t is bool_ else 3 if t is float64 else 2 if t._bits > 0 else 1


def _type_of(v):
    """The type that NumPy finds for a Python object in an array."""
    k = type(v)
    if k in _scalars:
        return k
    if isinstance(v, bool):
        return bool_
    if isinstance(v, int):
        for t in (int64, uint64):
            if t._lo <= v < t._hi:
                return t
        raise NotImplementedError("arrays of Python objects (this integer has more than 64 bits)")
    if isinstance(v, float):
        return float64
    if isinstance(v, ndarray) and not v.shape:
        return v.dtype
    if isinstance(v, (_list, tuple)):
        raise ValueError("setting an array element with a sequence. The requested array has an inhomogeneous shape")
    raise NotImplementedError(f"arrays of objects of type {k.__name__!r}")


def _item(t, v):
    """`v` as an element of type `t`: a Python integer has to fit, a NumPy scalar is cut down."""
    k = type(v)
    if k is ndarray and not v.shape:
        v = v[()]
        k = type(v)
    if not isinstance(v, (int, float)):
        if isinstance(v, (_list, tuple, ndarray)):
            raise ValueError("setting an array element with a sequence.")
        if isinstance(v, str):
            raise NotImplementedError("numbers from text")
        raise TypeError(f"int() argument must be a string, a bytes-like object or a real number, not '{k.__name__}'")
    if t is bool_:
        return bool(v)
    if t is float64:
        return float(v)
    x = int(v)
    if t._lo <= x < t._hi:
        return x
    if k is int:
        raise _out_of_bounds(t, x)
    if k in _ints:
        return t._wrap(x)
    raise NotImplementedError(f"the value of {v!r} as {t.__name__}")


def _elem(t, x):
    """The scalar for an element."""
    return x if t is bool_ else float64(x) if t is float64 else int.__new__(t, x)


def _cast(d, a, t):
    """A new list of the elements, of type `a`, converted to type `t`."""
    if a is t:
        return _list(d)
    if t is bool_:
        return [x != 0 for x in d]
    if t is float64:
        return [float(x) for x in d]
    if a is not float64:
        return [t._wrap(int(x)) for x in d]
    r = [int(x) for x in d]
    if not _all(t._lo <= x < t._hi for x in r):
        raise NotImplementedError(f"floats out of the range of {t.__name__}")
    return r


def _prod(xs):
    r = 1
    for x in xs:
        r *= x
    return r


def _shape(s):
    s = tuple(_index(x) for x in s) if isinstance(s, (_list, tuple, ndarray)) else (_index(s),)
    if _any(x < 0 for x in s):
        raise ValueError("negative dimensions are not allowed")
    return s


def _index(x):
    if isinstance(x, bool):
        raise TypeError("an integer is required")
    return int(_op.index(x))


class ndarray:
    """`_d` is the shared flat buffer; `_ix` maps positions of a view onto it (None when identical). The elements in the buffer are of the
    Python types `int`, `bool` and `float`, in the range of the type."""
    __slots__ = ("_d", "_ix", "shape", "dtype")
    __hash__ = None

    def __init__(self, shape, dtype=None, buffer=None):
        self.shape = _shape(shape)
        self.dtype = t = _dt(dtype)
        n = _prod(self.shape)
        if buffer is None:
            buffer = [_item(t, 0)] * n
        elif type(buffer) is not _list or len(buffer) != n:
            raise NotImplementedError("an array over the memory of another object")
        self._d = buffer
        self._ix = None

    def __init_subclass__(cls):
        raise NotImplementedError("subclasses of ndarray")

    def __class_getitem__(cls, item):
        return cls

    def __reduce__(self):
        return ndarray, (self.shape, self.dtype.__name__.rstrip("_"), self._copied())

    @property
    def ndim(self):
        return len(self.shape)

    @property
    def size(self):
        return _prod(self.shape)

    @property
    def itemsize(self):
        return self.dtype.itemsize

    @property
    def nbytes(self):
        return self.size * self.dtype.itemsize

    @property
    def T(self):
        sh = self.shape
        if len(sh) < 2:
            return self
        steps = [_prod(sh[i + 1:]) for i in range(len(sh))]
        pos = [0]
        for n, k in zip(sh[::-1], steps[::-1]):
            pos = [p + i * k for p in pos for i in range(n)]
        return _view(self, pos if self._ix is None else _tools.np_take(self._ix, pos), sh[::-1])

    @property
    def flat(self):
        return iter([_elem(self.dtype, x) for x in self._list()])

    def _list(self):
        d = self._d
        return d if self._ix is None else _tools.np_take(d, self._ix)

    def _copied(self):
        return _list(self._d) if self._ix is None else _tools.np_take(self._d, self._ix)

    def copy(self):
        return _make(self.shape, self.dtype, self._copied())

    __copy__ = copy

    def __deepcopy__(self, memo):
        return self.copy()

    def astype(self, t):
        t = _dt(t)
        return _make(self.shape, t, _cast(self._list(), self.dtype, t))

    def _keeps(self, shape):
        """Whether the elements are at regular distances in the new shape too: a view then, otherwise a copy."""
        ix, sh = self._ix, self.shape
        if ix is None or len(sh) == 1 or len(ix) < 2:
            return True
        old = []
        for i, n in enumerate(sh):
            if n != 1:
                old.append((n, ix[_prod(sh[i + 1:])] - ix[0]))
        i = 0
        new = [n for n in shape if n != 1]
        while new:
            # the fewest dimensions of both sides that have the same number of elements
            j, p, q = i + 1, new.pop(0), old[i][0]
            while p != q:
                if p < q:
                    p *= new.pop(0)
                else:
                    q *= old[j][0]
                    j += 1
            if _any(old[k][1] != old[k + 1][0] * old[k + 1][1] for k in range(i, j - 1)):
                return False
            i = j
        return True

    def reshape(self, *shape):
        if len(shape) == 1 and shape[0] is None:
            raise NotImplementedError("reshape(None)")
        if len(shape) == 1 and isinstance(shape[0], (tuple, _list)):
            shape = shape[0]
        elif not shape:
            raise TypeError("reshape() takes exactly 1 argument (0 given)")
        shape = tuple(_index(x) for x in shape)
        n = self.size
        if _sum(x < 0 for x in shape) > 1:
            raise ValueError("can only specify one unknown dimension")
        if _min(shape, default=0) < 0:
            k = _prod(s for s in shape if s >= 0)
            if k == 0 or n % k:
                raise ValueError(f"cannot reshape array of size {n} into shape {_sh(['newaxis' if s < 0 else s for s in shape])}")
            shape = tuple(n // k if s < 0 else s for s in shape)
        if _prod(shape) != n:
            raise ValueError(f"cannot reshape array of size {n} into shape {_sh(shape)}")
        if not self._keeps(shape):
            return _make(shape, self.dtype, self._copied())
        r = _make(shape, self.dtype, self._d)
        r._ix = self._ix
        return r

    reshape = _tools.np_reshape(reshape)

    def flatten(self):
        return _make((self.size,), self.dtype, self._copied())

    def ravel(self):
        ix = self._ix
        if ix and ix != _list(range(ix[0], ix[0] + len(ix))):
            return self.flatten()
        return self.reshape(-1)

    def tolist(self):
        return _nest(self._list(), self.shape)

    def item(self, *i):
        if not i:
            if self.size != 1:
                raise ValueError("can only convert an array of size 1 to a Python scalar")
            return self._list()[0]
        if len(i) == 1 and not isinstance(i[0], tuple):
            n, k = self.size, _index(i[0])
            if not -n <= k < n:
                raise IndexError(f"index {k} is out of bounds for size {n}")
            return self._list()[k]
        i = i[0] if len(i) == 1 else i
        if len(i) != len(self.shape):
            raise ValueError("incorrect number of indices for array")
        x = self[tuple(_index(k) for k in i)]
        return x if self.dtype is bool_ else x.item()

    def tobytes(self):
        k = self.dtype.itemsize
        if self.dtype is float64:
            import struct
            return struct.pack(f"<{self.size}d", *self._list())
        m = (1 << 8 * k) - 1
        return b"".join([(int(x) & m).to_bytes(k, "little") for x in self._list()])

    def __len__(self):
        if not self.shape:
            raise TypeError("len() of unsized object")
        return self.shape[0]

    def __iter__(self):
        if not self.shape:
            raise TypeError("iteration over a 0-d array")
        if len(self.shape) == 1:
            t = self.dtype
            return iter([_elem(t, x) for x in self._list()])
        return iter([self[i] for i in range(self.shape[0])])

    def __contains__(self, x):
        return (self == x).any()

    def _sel(self, key):
        """Flat positions, resulting shape (None for one element) and whether they make a view, for an index expression."""
        sh = self.shape
        if type(key) is int and len(sh) == 1:
            i = key + sh[0] if key < 0 else key
            if not 0 <= i < sh[0]:
                raise IndexError(f"index {key} is out of bounds for axis 0 with size {sh[0]}")
            return i, None, False
        if type(key) is slice and len(sh) == 1:
            r = _list(range(sh[0])[key])
            return r, (len(r),), True
        keys, used, dots, chosen, view = [], 0, None, False, True
        for k in key if isinstance(key, tuple) else (key,):
            if k is ...:
                if dots is not None:
                    raise IndexError("an index can only have a single ellipsis ('...')")
                dots = len(keys)
                continue
            if isinstance(k, (_list, ndarray)):
                k = k if isinstance(k, ndarray) else array(k) if k else _make((0,), int64, [])
                if k.dtype is float64:
                    raise IndexError("arrays used as indices must be of integer (or boolean) type")
                if not k.shape:
                    if k.dtype is bool_:
                        raise NotImplementedError("a boolean without dimensions as an index")
                    k, view = k.item(), False
                elif k.dtype is bool_:
                    for a, n in enumerate(k.shape):
                        if used + a < len(sh) and sh[used + a] != n:
                            raise IndexError(f"boolean index did not match indexed array along axis {used + a}; size of axis is {sh[used + a]} "
                                             f"but size of corresponding boolean axis is {n}")
                    at = [i for i, x in enumerate(k._list()) if x]
                    for a, n in enumerate(k.shape):
                        q = _prod(k.shape[a + 1:])
                        keys.append(((len(at),), [i // q % n for i in at]))
                    used += len(k.shape)
                    chosen = True
                    continue
                else:
                    keys.append((k.shape, k._list()))
                    used += 1
                    chosen = True
                    continue
            elif isinstance(k, bool):
                raise NotImplementedError("a boolean without dimensions as an index")
            elif not (k is None or isinstance(k, slice) or hasattr(k, "__index__")):
                raise IndexError("only integers, slices (`:`), ellipsis (`...`), numpy.newaxis (`None`) and integer or boolean arrays are valid indices")
            keys.append(k)
            used += k is not None
        if used > len(sh):
            raise IndexError(f"too many indices for array: array is {len(sh)}-dimensional, but {used} were indexed")
        at = len(keys) if dots is None else dots
        keys[at:at] = [slice(None)] * (len(sh) - used)
        # the axes of the result, each with what its indices add to the position; those of arrays and numbers next to them are walked together
        axes, base, axis, picked, places = [], 0, 0, [], []
        for place, k in enumerate(keys):
            if k is None:
                axes.append((1, [0]))
                continue
            n, step = sh[axis], _prod(sh[axis + 1:])
            if isinstance(k, slice):
                r = [i * step for i in range(n)[k]]
                axes.append((len(r), r))
            else:
                shape, xs = k if isinstance(k, tuple) else ((), [_index(k)])
                for x in xs:
                    if not -n <= x < n:
                        raise IndexError(f"index {x} is out of bounds for axis {axis} with size {n}")
                xs = [(x + n if x < 0 else x) * step for x in xs]
                if chosen:
                    if not picked:
                        first = len(axes)
                    picked.append((shape, xs))
                    places.append(place)
                else:
                    base += xs[0]
            axis += 1
        out = [n for n, _ in axes]
        steps = [r for _, r in axes]
        if chosen:
            view, shape = False, ()
            for s, _ in picked:
                try:
                    shape = _common(shape, s)
                except ValueError:
                    raise IndexError("shape mismatch: indexing arrays could not be broadcast together with shapes " + " ".join(_sh(s) for s, _ in picked)) from None
            if places != _list(range(places[0], places[0] + len(places))):
                first = 0
            xs = [_sum(x) for x in zip(*[_spread(d, s, shape) for s, d in picked])]
            out[first:first] = shape
            steps.insert(first, xs)
        elif not axes and dots is None:
            return base, None, False
        pos = [base]
        for r in steps:
            pos = [p + i for p in pos for i in r]
        return pos, tuple(out), view

    def __getitem__(self, key):
        p, sh, view = self._sel(key)
        ix = self._ix
        if sh is None:
            return _elem(self.dtype, self._d[p if ix is None else ix[p]])
        if ix is not None:
            p = _tools.np_take(ix, p)
        return _view(self, p, sh) if view else _make(sh, self.dtype, _tools.np_take(self._d, p))

    def __setitem__(self, key, v):
        p, sh, _ = self._sel(key)
        t, d, ix = self.dtype, self._d, self._ix
        if sh is None:
            if isinstance(v, (_list, tuple)):
                raise TypeError("only 0-dimensional arrays can be converted to Python scalars")
            d[p if ix is None else ix[p]] = _item(t, v)
            return
        if not isinstance(v, ndarray):
            v = array(v, t)
            if len(v.shape) > len(sh):
                raise ValueError(f"setting an array element with a sequence. The requested array would exceed the maximum number of dimension of {len(sh)}.")
        s = v.shape
        while len(s) > len(sh) and s[0] == 1:
            s = s[1:]
        vals = _cast(_broadcast_to(v._list(), s, sh), v.dtype, t)
        _tools.np_put(d, p if ix is None else _tools.np_take(ix, p), vals)

    __getitem__, __setitem__ = _tools.np_getitem(__getitem__), _tools.np_setitem(__setitem__)

    def _axis(self, axis):
        if type(axis) is tuple:
            raise NotImplementedError("several axes")
        axis, n = _index(axis), len(self.shape)
        if not -n <= axis < n:
            raise AxisError(f"axis {axis} is out of bounds for array of dimension {n}")
        return axis % n

    def _red(self, f, axis, t):
        """`f` of all elements, or of those along an axis, as elements of type `t`."""
        if axis is None:
            return _elem(t, f(self._list()))
        axis = self._axis(axis)
        n = self.shape[axis]
        inner = _prod(self.shape[axis + 1:])
        outer = _prod(self.shape[:axis])
        d = self._list()
        r = [f([d[(o * n + k) * inner + i] for k in range(n)]) for o in range(outer) for i in range(inner)]
        return _result(self.shape[:axis] + self.shape[axis + 1:], t, r)

    def sum(self, axis=None):
        if self.dtype is float64:
            if len(self.shape) > 1 and (axis is not None or self._ix is not None):
                raise NotImplementedError("sums of floats along an axis: their order, and so the last digit, is that of NumPy only for a whole array")
            return self._red(_float_sum, axis, float64)
        t = uint64 if self.dtype is not bool_ and self.dtype._bits < 0 else int64
        return self._red(lambda x: t._wrap(_sum(x)), axis, t)
    sum = _tools.np_sum(sum, int64, uint64)

    def _extreme(self, f, name, axis):
        if not self.size and (axis is None or not self.shape[self._axis(axis)]):
            raise ValueError(f"zero-size array to reduction operation {name} which has no identity")
        if self.dtype is float64:
            return self._red(lambda x: _math.nan if _any(y != y for y in x) else f(x), axis, float64)
        return self._red(f, axis, self.dtype)

    def max(self, axis=None):
        return self._extreme(_max, "maximum", axis)

    def min(self, axis=None):
        return self._extreme(_min, "minimum", axis)

    def mean(self):
        n = self.size
        if not n:
            return float64(_math.nan)
        if self.dtype is float64:
            return self.sum() / n
        if _sum(map(_abs, self._list())) > 1 << 53:
            raise NotImplementedError("the mean of integers whose sum is not exact as a float")
        return float64(_sum(self._list()) / n)

    def all(self):
        return _all(self._list())

    def any(self):
        return _any(self._list())

    def dot(self, o):
        return dot(self, o)

    def fill(self, v):
        self[...] = _item(self.dtype, v)

    def __matmul__(self, o):
        return _matmul(self, o)

    def __rmatmul__(self, o):
        return _matmul(o, self)

    def __neg__(self):
        if self.dtype is bool_:
            raise TypeError("The numpy boolean negative, the `-` operator, is not supported, use the `~` operator or the logical_not function instead.")
        return self._each(_op.neg)

    def __pos__(self):
        if self.dtype is bool_:
            raise TypeError("ufunc 'positive' did not contain a loop with signature matching types BoolDType -> None")
        return self._each(_op.pos)

    def __abs__(self):
        return self._each(_abs) if self.dtype is not bool_ else self._each(bool)

    def __invert__(self):
        if self.dtype is float64:
            raise TypeError("ufunc 'invert' not supported for the input types")
        return self._each(_op.invert if self.dtype is not bool_ else _op.not_)

    def _each(self, f):
        t = self.dtype
        r = [f(x) for x in self._list()]
        return _result(self.shape, t, [t._wrap(x) for x in r] if t in _ints else r)

    def __bool__(self):
        if self.size != 1:
            raise ValueError("The truth value of an array with more than one element is ambiguous. Use a.any() or a.all()" if self.size else
                             "The truth value of an empty array is ambiguous. Use `array.size > 0` to check that an array is not empty.")
        return bool(self._list()[0])

    def _one(self):
        if self.shape:
            raise TypeError("only 0-dimensional arrays can be converted to Python scalars")
        return self._list()[0]

    def __int__(self):
        return int(self._one())

    def __float__(self):
        return float(self._one())

    def __index__(self):
        if self.shape or self.dtype not in _ints:
            raise TypeError("only integer scalar arrays can be converted to a scalar index")
        return self._one()

    def __repr__(self):
        t = "" if self.dtype in (int64, float64, bool_) and self.size else f"dtype={self.dtype.__name__.rstrip('_')}"
        if not self.size:
            return f"array([], {'' if len(self.shape) == 1 else f'shape={self.shape}, '}{t})"
        s = "array(" + _text(self, ", ", "array(")
        if not t:
            return s + ")"
        line = len(s) - (s.rfind("\n") + 1)
        return s + ("," + "\n" + " " * 6 if line + len(t) + 3 > 75 else ", ") + t + ")"

    def __str__(self):
        return "[]" if not self.size else _text(self, " ", "")


def _make(shape, t, d):
    """An array with a buffer of its own, or that of another array."""
    r = ndarray.__new__(ndarray)
    r.shape, r.dtype, r._d, r._ix = shape, t, d, None
    return r


def _view(a, ix, shape):
    r = _make(shape, a.dtype, a._d)
    r._ix = ix
    return r


def _result(shape, t, d):
    """What NumPy returns from an operation: an array, or a scalar when there are no dimensions."""
    return _make(shape, t, d) if shape else _elem(t, d[0])


def _text(a, sep, prefix):
    if a.dtype is float64:
        words = _float_words(a)
    else:
        words = [str(x) for x in a._list()]
        k = _max(map(len, words))
        words = [w.rjust(k) for w in words]
    if a.size > 1000:
        raise NotImplementedError("the text of an array of more than 1000 elements")
    if not a.shape:
        return words[0]
    return _rows(words, a.shape, sep, " " * (len(prefix) + 1), 75)


def _line(words, sep, indent, width):
    out, line = [], indent
    for i, w in enumerate(words):
        if len(line) + len(w) > width - _max(len(sep.rstrip()), 1) and len(line) > len(indent):
            out.append(line.rstrip())
            line = indent
        line += w + (sep if i < len(words) - 1 else "")
    return "[" + "\n".join(out + [line])[len(indent):] + "]"


def _rows(words, sh, sep, indent, width):
    if len(sh) == 1:
        return _line(words, sep, indent, width)
    k = len(words) // sh[0]
    return "[" + (sep.rstrip() + "\n" * (len(sh) - 1) + indent).join(
        _rows(words[i * k:(i + 1) * k], sh[1:], sep, indent + " ", width - 1) for i in range(sh[0])) + "]"


def _float_words(a):
    xs = [x for x in a._list() if _math.isfinite(x)]
    big = [_abs(x) for x in xs if x]
    if big and (_max(big) >= 1e8 or _min(big) < 1e-4 or _max(big) / _min(big) > 1000):
        raise NotImplementedError("the text of an array of floats in scientific notation")
    words = []
    for x in xs:
        w = format(x, ".8f").rstrip("0")
        if float(w + "0") != x and len(repr(x).partition(".")[2]) <= 8:
            raise NotImplementedError(f"the text of {x!r} in an array")
        words.append(w.partition("."))
    left, right = _max((len(w[0]) for w in words), default=0), _max((len(w[2]) for w in words), default=0)
    words = iter([w[0].rjust(left) + "." + w[2].ljust(right) for w in words])
    r = [next(words) if _math.isfinite(x) else str(x) for x in a._list()]
    k = _max(map(len, r))
    return [w.rjust(k) for w in r]


def _float_sum(d):
    """NumPy's order of additions: in blocks of at most 128 elements, eight sums in each."""
    n = len(d)
    if n < 8:
        r = -0.0
        for x in d:
            r += x
        return r if n else 0.0
    if n <= 128:
        s = _list(d[:8])
        for i in range(8, n - n % 8, 8):
            for j in range(8):
                s[j] += d[i + j]
        r = ((s[0] + s[1]) + (s[2] + s[3])) + ((s[4] + s[5]) + (s[6] + s[7]))
        for x in d[n - n % 8:]:
            r += x
        return r
    k = n // 2
    k -= k % 8
    return _float_sum(d[:k]) + _float_sum(d[k:])


def _operand(v):
    """Shape, elements and type of an operand. The type is `int` for a Python integer, which takes that of the other operand. None for others."""
    k = type(v)
    if k is ndarray:
        return v.shape, v._list(), v.dtype
    if k is int:
        return (), [v], int
    if k in _ints:
        return (), [int(v)], k
    if isinstance(v, (_list, tuple)):
        v = array(v)
        return v.shape, v._list(), v.dtype
    if isinstance(v, bool):
        return (), [v], bool_
    if isinstance(v, int):
        return (), [int(v)], _type_of(int(v))
    if isinstance(v, float):
        return (), [float(v)], float64
    return None


def _spread(d, s, sh):
    """The elements of shape `s`, repeated for shape `sh`."""
    if s == sh:
        return d
    if len(d) == 1:
        return d * _prod(sh)
    s = (1,) * (len(sh) - len(s)) + s
    pos = [0]
    for p, q in zip(s, sh):
        r = range(q) if p != 1 else (0,) * q
        pos = [x * p + i for x in pos for i in r]
    return _tools.np_take(d, pos)


_symbols = {"add": "+", "sub": "-", "mul": "*", "truediv": "/", "floordiv": "//", "mod": "%", "pow": "**", "and": "&", "or": "|", "xor": "^",
            "lshift": "<<", "rshift": ">>"}
_ufuncs = {"add": "add", "sub": "subtract", "mul": "multiply", "truediv": "divide", "floordiv": "floor_divide", "mod": "remainder", "pow": "power",
           "and": "bitwise_and", "or": "bitwise_or", "xor": "bitwise_xor", "lshift": "left_shift", "rshift": "right_shift"}


def _truediv(x, y):
    if y == 0:
        return _math.nan if x == 0 or x != x else _math.copysign(_math.inf, x) * _math.copysign(1.0, y)
    return x / y


def _floordiv(x, y):
    return x // y if y else _truediv(x, y)


def _mod(x, y):
    return x % y if y else _math.nan


def _pow(x, y):
    r = x * x if y == 2 else x ** y
    if isinstance(r, complex):
        return _math.nan
    return r


_floats = {"add": _op.add, "sub": _op.sub, "mul": _op.mul, "truediv": _truediv, "floordiv": _floordiv, "mod": _mod, "pow": _pow}


def _binary(name, a, b, out=None):
    """`out`: the array that takes the result, in an operation in place. As in NumPy the types are looked at before the shapes."""
    x, y = _operand(a), _operand(b)
    if x is None or y is None:
        return NotImplemented
    (sa, da, ta), (sb, db, tb) = x, y
    # a Python integer takes the type of the other operand, and has to be in its range
    t = tb if ta is int else ta if tb is int else _promote(ta, tb)
    if t is bool_ and int in (ta, tb):
        t = int64
    if t in _ints:
        for k, d in (ta, da), (tb, db):
            if k is int and not t._lo <= d[0] < t._hi:
                raise _out_of_bounds(t, d[0])
    f = None
    if t is bool_:
        f = {"and": _op.and_, "mul": _op.and_, "or": _op.or_, "add": _op.or_, "xor": _op.xor}.get(name)
        if f is None and name == "sub":
            raise TypeError("numpy boolean subtract, the `-` operator, is not supported, use the bitwise_xor, the `^` operator, or the logical_xor "
                            "function instead.")
        t = int8 if f is None else t
    if name == "truediv":
        t = float64
    if t is float64 and name not in _floats:
        raise TypeError(f"ufunc '{_ufuncs[name]}' not supported for the input types, and the inputs could not be safely coerced to any supported "
                        "types according to the casting rule ''safe''")
    if out is not None and _kind(t) > _kind(out.dtype):
        x, y = (x.__name__.rstrip("_") for x in (t, out.dtype))
        raise TypeError(f"Cannot cast ufunc '{_ufuncs[name]}' output from dtype('{x}') to dtype('{y}') with casting rule 'same_kind'")
    sh = sa if sa == sb else _common(sa, sb)
    if out is not None and sh != out.shape:
        raise ValueError(f"non-broadcastable output operand with shape {_sh(out.shape)} doesn't match the broadcast shape {_sh(sh)}")
    if f is not None:
        return _result(sh, t, [f(x, y) for x, y in zip(_spread(da, sa, sh), _spread(db, sb, sh))])
    if t is float64:
        f = _floats[name]
        return _result(sh, t, [f(float(x), float(y)) for x, y in zip(_spread(da, sa, sh), _spread(db, sb, sh))])
    da, db = ([int(x) for x in _spread(d, s, sh)] for d, s in ((da, sa), (db, sb)))
    if name == "pow":
        if _any(y < 0 for y in db):
            raise ValueError("Integers to negative integer powers are not allowed.")
        m = 1 << 64
        return _result(sh, t, [t._wrap(pow(x, y, m)) for x, y in zip(da, db)])
    return _result(sh, t, _tools.np_vector(name, t._bits, da, db))


def _compare(name, a, b):
    y = _operand(b)
    if y is None:
        if name not in ("eq", "ne"):
            return NotImplemented
        if not (b is None or isinstance(b, str)):
            raise NotImplementedError(f"comparing an array with an object of type {type(b).__name__!r}")
        return _result(a.shape, bool_, [name == "ne"] * a.size)
    (sa, da, ta), (sb, db, tb) = _operand(a), y
    sh = sa if sa == sb else _common(sa, sb)
    if float64 in (ta, tb):
        da, db = [float(x) for x in da], [float(x) for x in db]
    f = getattr(_op, name)
    return _result(sh, bool_, [f(x, y) for x, y in zip(_spread(da, sa, sh), _spread(db, sb, sh))])


def _in_place(name):
    def op(s, o):
        r = _binary(name, s, o, s)
        if r is not NotImplemented:
            s[...] = r
            return s
        return r
    return op


for _n in _symbols:
    setattr(ndarray, f"__{_n}__", _tools.np_binary(_general(_n), _n, False))
    setattr(ndarray, f"__r{_n}__", _tools.np_binary(_general(_n, True), _n, True))
    setattr(ndarray, f"__i{_n}__", _in_place(_n))
_ns = {}
_divmods(_ns)
for _n, _f in _ns.items():
    setattr(ndarray, _n, _f)
for _n in ("eq", "ne", "lt", "le", "gt", "ge"):
    setattr(ndarray, f"__{_n}__", lambda s, o, n=_n: _compare(n, s, o))


def _nest(d, sh):
    if not sh:
        return d[0]
    if len(sh) == 1:
        return _list(d)
    k = _prod(sh[1:])
    return [_nest(d[i * k:(i + 1) * k], sh[1:]) for i in range(sh[0])]


def _common(a, b):
    n = _max(len(a), len(b))
    x, y = (1,) * (n - len(a)) + a, (1,) * (n - len(b)) + b
    out = []
    for p, q in zip(x, y):
        if p != q and p != 1 and q != 1:
            raise ValueError(f"operands could not be broadcast together with shapes {_sh(a)} {_sh(b)} ")
        out.append(q if p == 1 else p)
    return tuple(out)


def _sh(s):
    return "(" + ",".join(map(str, s)) + ("," if len(s) == 1 else "") + ")"


def _broadcast_to(d, s, sh):
    t = (1,) * (len(sh) - len(s)) + s
    if len(t) > len(sh) or _any(p != q and p != 1 for p, q in zip(t, sh)):
        raise ValueError(f"could not broadcast input array from shape {_sh(s)} into shape {_sh(sh)}")
    return _spread(d, s, sh)


def _matmul(a, b):
    if not (isinstance(a, (ndarray, _list, tuple)) and isinstance(b, (ndarray, _list, tuple))):
        if isinstance(a, (int, float)) or isinstance(b, (int, float)):
            raise ValueError("matmul: Input operand 1 does not have enough dimensions (has 0, gufunc core with signature (n?,k),(k,m?)->(n?,m?) requires 1)")
        return NotImplemented
    a, b = asarray(a), asarray(b)
    if not a.shape or not b.shape:
        raise ValueError("matmul: Input operand 0 does not have enough dimensions (has 0, gufunc core with signature (n?,k),(k,m?)->(n?,m?) requires 1)")
    if len(a.shape) > 2 or len(b.shape) > 2:
        raise NotImplementedError("products of arrays of more than two dimensions")
    n, m = a.shape if len(a.shape) == 2 else (1, a.shape[0])
    q, k = b.shape if len(b.shape) == 2 else (b.shape[0], 1)
    if q != m:
        raise ValueError(f"matmul: Input operand 1 has a mismatch in its core dimension 0, with gufunc signature (n?,k),(k,m?)->(n?,m?) (size {q} is "
                         f"different from {m})")
    t = _promote(a.dtype, b.dtype)
    x, y = _cast(a._list(), a.dtype, t), _cast(b._list(), b.dtype, t)
    if t in _ints:
        r = _tools.np_matmul(t._bits, x, y, n, m, k)
    elif t is bool_:
        r = [_any(x[i * m + q] and y[q * k + j] for q in range(m)) for i in range(n) for j in range(k)]
    else:
        r = [_float_sum([x[i * m + q] * y[q * k + j] for q in range(m)]) for i in range(n) for j in range(k)]
    return _result(a.shape[:-1] + b.shape[1:], t, r)


def array(v, dtype=None, copy=True):
    if copy is False and not isinstance(v, ndarray):
        raise ValueError("Unable to avoid copy while creating an array as requested.")
    if isinstance(v, ndarray):
        t = v.dtype if dtype is None else _dt(dtype)
        if copy or t is not v.dtype:
            if copy is False:
                raise ValueError("Unable to avoid copy while creating an array as requested.")
            return v.astype(t)
        return v
    t = None if dtype is None else _dt(dtype)
    if t in _ints and isinstance(v, (_list, tuple)):
        d = _tools.np_ints(t._bits, v)
        if d is not None:
            return _make((len(d),), t, d)
    sh, x = [], v
    while isinstance(x, (_list, tuple, range)) or isinstance(x, ndarray) and x.shape:
        sh.append(len(x))
        if not len(x):
            break
        x = x[0]
    d = [v]
    for i, n in enumerate(sh):
        nx = []
        for y in d:
            if not (isinstance(y, (_list, tuple, range)) or isinstance(y, ndarray) and y.shape) or len(y) != n:
                raise ValueError(f"setting an array element with a sequence. The requested array has an inhomogeneous shape after {i} dimensions. "
                                 f"The detected shape was {tuple(sh[:i])} + inhomogeneous part.")
            nx.extend(y)
        d = nx
    if t is None:
        t = _type_of(d[0]) if d else float64
        for y in d:
            t = _promote(t, _type_of(y))
    return _make(tuple(sh), t, [_item(t, y) for y in d])


def asarray(v, dtype=None):
    return array(v, dtype, None)


list = _list


def full(shape, v, dtype=None):
    if isinstance(v, (_list, tuple, ndarray)):
        raise NotImplementedError("full() of an array")
    t = _type_of(v) if dtype is None else _dt(dtype)
    sh = _shape(shape)
    return _make(sh, t, [_item(t, v)] * _prod(sh))


def zeros(shape, dtype=float): return full(shape, 0, dtype)
def ones(shape, dtype=float): return full(shape, 1, dtype)
empty = zeros
def zeros_like(a, dtype=None): a = asarray(a); return zeros(a.shape, dtype or a.dtype)
def ones_like(a, dtype=None): a = asarray(a); return ones(a.shape, dtype or a.dtype)
empty_like = zeros_like


def arange(*a, dtype=None):
    if not _all(isinstance(x, int) and not isinstance(x, bool) for x in a):
        raise NotImplementedError("arange() of anything but integers")
    r = _list(range(*map(int, a)))
    t = int64 if dtype is None else _dt(dtype)
    if dtype is None:
        for x in a:
            t = _promote(t, _type_of(x))
    if t in _ints and r and not (t._lo <= _min(r[0], r[-1]) and _max(r[0], r[-1]) < t._hi):
        raise NotImplementedError(f"arange() out of the range of {t.__name__}")
    return _make((len(r),), t, [_item(t, x) for x in r])


def eye(n, dtype=float):
    n, t = _index(n), _dt(dtype)
    return _make((n, n), t, [_item(t, int(i == j)) for i in range(n) for j in range(n)])


identity = eye
def sum(a, axis=None): return asarray(a).sum(axis)
def matmul(a, b): return _matmul(a, b)


def dot(a, b):
    a, b = asarray(a), asarray(b)
    return a @ b if a.shape and b.shape else a * b


def array_equal(a, b):
    a, b = asarray(a), asarray(b)
    return a.shape == b.shape and _all(asarray(a == b)._list())


def any(a): return asarray(a).any()
def all(a): return asarray(a).all()


def concatenate(xs, axis=0):
    xs = [asarray(x) for x in xs]
    if not xs:
        raise ValueError("need at least one array to concatenate")
    if axis is None:
        xs, axis = [x.ravel() for x in xs], 0
    if not _all(x.shape for x in xs):
        raise ValueError("zero-dimensional arrays cannot be concatenated")
    first, t = xs[0].shape, xs[0].dtype
    axis = xs[0]._axis(axis)
    for i, x in enumerate(xs):
        if len(x.shape) != len(first):
            raise ValueError(f"all the input array dimensions except for the concatenation axis must match exactly, but the array at index 0 has "
                             f"{len(first)} dimension(s) and the array at index {i} has {len(x.shape)} dimension(s)")
        for k, (p, q) in enumerate(zip(first, x.shape)):
            if k != axis and p != q:
                raise ValueError(f"all the input array dimensions except for the concatenation axis must match exactly, but along dimension {k}, the "
                                 f"array at index 0 has size {p} and the array at index {i} has size {q}")
        t = _promote(t, x.dtype)
    parts = [(_cast(x._list(), x.dtype, t), _prod(x.shape[axis:])) for x in xs]
    out = []
    for o in range(_prod(first[:axis])):
        for d, k in parts:
            out += d[o * k:(o + 1) * k]
    return _make(first[:axis] + (_sum(x.shape[axis] for x in xs),) + first[axis + 1:], t, out)


def frombuffer(b, dtype=float):
    """Only for `bytes`: what others hold can change, and the array would have to change with it."""
    if not isinstance(b, bytes):
        raise NotImplementedError(f"an array over the memory of an object of type {type(b).__name__!r}")
    t = _dt(dtype)
    k = t.itemsize
    if len(b) % k:
        raise ValueError("buffer size must be a multiple of element size")
    if t is float64:
        import struct
        d = _list(struct.unpack(f"<{len(b) // 8}d", b))
    else:
        d = [int.from_bytes(b[i:i + k], "little", signed=t is not bool_ and t._bits > 0) for i in range(0, len(b), k)]
        if t is bool_:
            d = [x != 0 for x in d]
    return _make((len(d),), t, d)
