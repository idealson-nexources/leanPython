"""Small subset of NumPy: n-dimensional arrays over lists, with wrapping integers."""
import builtins as _b
import operator as _op
import _tools

__version__ = "2.0.0"


def _wrapper(bits, signed):
    if signed:
        h, m = 1 << (bits - 1), (1 << bits) - 1
        lo = -h
        return lambda x: x if lo <= x < h else ((x + h) & m) - h
    m = (1 << bits) - 1
    return lambda x: x & m


class generic:
    pass


def _int(name, bits, signed):
    w = _wrapper(bits, signed)

    def __new__(cls, v=0):
        return int.__new__(cls, w(int(v)))
    ns = {"__new__": __new__, "_wrap": staticmethod(w), "itemsize": bits // 8, "_bits": bits if signed else -bits, "item": lambda self: int(self),
          "__repr__": lambda self: f"np.{name}({int(self)})", "__str__": lambda self: str(int(self))}
    for n in ("add", "sub", "mul", "floordiv", "mod", "and", "or", "xor", "lshift", "rshift"):
        ns[f"__{n}__"], ns[f"__r{n}__"] = (_tools.np_scalar_op(n, bits, signed, r) for r in (False, True))
    cls = type(name, (int, generic), ns)
    return cls


int8, int16, int32, int64 = (_int(f"int{b}", b, True) for b in (8, 16, 32, 64))
uint8, uint16, uint32, uint64 = (_int(f"uint{b}", b, False) for b in (8, 16, 32, 64))
intp = int_ = int64


class float64(float, generic):
    itemsize = 8

    @staticmethod
    def _wrap(x):
        return float(x)

    def item(self):
        return float(self)

    def __repr__(self):
        return f"np.float64({float(self)!r})"

    def __str__(self):
        return float.__repr__(self)


def _float_op(n):
    f = getattr(float, n)

    def op(self, o):
        x = f(self, o)
        return x if x is NotImplemented else float64(x)
    return op


for _n in ("add", "sub", "mul", "truediv", "floordiv", "mod", "pow"):
    for _r in ("", "r"):
        setattr(float64, f"__{_r}{_n}__", _float_op(f"__{_r}{_n}__"))
generic._float = float64


class bool_(generic):
    itemsize = 1

    @staticmethod
    def _wrap(x):
        return bool(x)

    def __new__(cls, v=False):
        return bool(v)


class dtype:
    def __new__(cls, t):
        return _dt(t)


def _dt(t):
    if t is None or t is int:
        return int64
    if t is float:
        return float64
    if t is bool:
        return bool_
    return globals()[t] if isinstance(t, str) else t


def _prod(xs):
    r = 1
    for x in xs:
        r *= x
    return r


_names = {_op.add: "add", _op.sub: "sub", _op.mul: "mul", _op.floordiv: "floordiv", _op.mod: "mod", _op.and_: "and", _op.or_: "or", _op.xor: "xor",
          _op.lshift: "lshift", _op.rshift: "rshift"}


class ndarray:
    """`_d` is the shared flat buffer; `_ix` maps positions of a view onto it (None when identical)."""
    __slots__ = ("_d", "_ix", "shape", "dtype")
    __hash__ = None

    def __init__(self, shape, dtype=None, buffer=None):
        self.shape = (shape,) if isinstance(shape, int) else tuple(shape)
        self.dtype = _dt(dtype)
        self._d = [0] * _prod(self.shape) if buffer is None else buffer
        self._ix = None

    def __class_getitem__(cls, item):
        return cls

    def __reduce__(self):
        return type(self), (self.shape, self.dtype.__name__, list(self._list()))

    @property
    def ndim(self):
        return len(self.shape)

    @property
    def size(self):
        return _prod(self.shape)

    @property
    def nbytes(self):
        return self.size * self.dtype.itemsize

    @property
    def T(self):
        if len(self.shape) < 2:
            return self
        r, c = self.shape
        ix = self._ix or range(r * c)
        return _view(self, [ix[i * c + j] for j in range(c) for i in range(r)], (c, r))

    @property
    def flat(self):
        return iter(self._list())

    def _list(self):
        d = self._d
        return d if self._ix is None else _tools.np_take(d, self._ix)

    def copy(self):
        return ndarray(self.shape, self.dtype, _b.list(self._list()))

    def astype(self, t):
        t = _dt(t)
        w = t._wrap
        return ndarray(self.shape, t, [w(x if t is float64 else int(x)) for x in self._list()])

    def reshape(self, *shape):
        if len(shape) == 1 and isinstance(shape[0], (tuple, list)):
            shape = tuple(shape[0])
        n = self.size
        if -1 in shape:
            k = _prod(s for s in shape if s != -1)
            shape = tuple(n // k if s == -1 else s for s in shape)
        if _prod(shape) != n:
            raise ValueError(f"cannot reshape array of size {n} into shape {shape}")
        r = ndarray(shape, self.dtype, self._d)
        r._ix = self._ix
        return r

    def flatten(self):
        return self.copy().reshape(-1)
    ravel = lambda self: self.reshape(-1)

    def tolist(self):
        return _nest(self._list(), self.shape)

    def item(self, i=0):
        return self._list()[i]

    def tobytes(self):
        k = self.dtype.itemsize
        m = (1 << 8 * k) - 1
        return b"".join((x & m).to_bytes(k, "little") for x in self._list())

    def __len__(self):
        if not self.shape:
            raise TypeError("len() of unsized object")
        return self.shape[0]

    def __iter__(self):
        if len(self.shape) == 1:
            t = self.dtype
            return iter([t(x) for x in self._list()])
        return iter([self[i] for i in range(self.shape[0])])

    def _sel(self, key):
        """Flat positions and resulting shape for an index expression."""
        sh = self.shape
        if type(key) is int and len(sh) == 1:
            i = key + sh[0] if key < 0 else key
            if not 0 <= i < sh[0]:
                raise IndexError(f"index {key} is out of bounds for axis 0 with size {sh[0]}")
            return i, None
        if type(key) is slice and len(sh) == 1:
            r = _b.list(range(sh[0])[key])
            return r, (len(r),)
        if isinstance(key, ndarray) and key.dtype is bool_ and key.shape == sh:
            pos = [i for i, x in enumerate(key._list()) if x]
            return pos, (len(pos),)
        if not isinstance(key, tuple):
            key = (key,)
        if ... in [k for k in key if not isinstance(k, ndarray)]:
            i = key.index(...)
            key = key[:i] + (slice(None),) * (len(sh) - len(key) + 1) + key[i + 1:]
        key += (slice(None),) * (len(sh) - len(key))
        pos, out = [0], []
        for axis, (k, n) in enumerate(zip(key, sh)):
            if isinstance(k, slice):
                r = range(n)[k]
                out.append(len(r))
            elif isinstance(k, (list, ndarray)):
                r = k.tolist() if isinstance(k, ndarray) else k
                if r and isinstance(r[0], bool):
                    r = [i for i, x in enumerate(r) if x]
                out.append(len(r))
            else:
                i = k + n if k < 0 else k
                if not 0 <= i < n:
                    raise IndexError(f"index {k} is out of bounds for axis {axis} with size {n}")
                r = (i,)
            pos = [p * n + i for p in pos for i in r]
        return (pos, tuple(out)) if out else (pos[0], None)

    def __getitem__(self, key):
        p, sh = self._sel(key)
        if sh is None:
            return self.dtype(self._d[p if self._ix is None else self._ix[p]])
        return _view(self, p if self._ix is None else _tools.np_take(self._ix, p), sh)

    def __setitem__(self, key, v):
        p, sh = self._sel(key)
        w = self.dtype._wrap
        d, ix = self._d, self._ix
        if sh is None:
            d[p if ix is None else ix[p]] = w(int(v) if self.dtype is not float64 else v)
            return
        if not isinstance(v, ndarray):
            v = array(v)
        vals = _broadcast_to(v, sh)
        if ix is None and len(p) == len(d) and v.dtype is self.dtype:
            d[:] = vals
            return
        vals = _b.list(vals)
        if v.dtype is not self.dtype:
            vals = [w(x) for x in vals]
        _tools.np_put(d, p if ix is None else _tools.np_take(ix, p), vals)

    __getitem__, __setitem__ = _tools.np_getitem(__getitem__), _tools.np_setitem(__setitem__)

    def _bin(self, o, f, swap=False, t=None):
        if not isinstance(o, ndarray):
            if isinstance(o, (list, tuple)):
                o = array(o)
            else:
                a = self._list()
                t = t or (float64 if isinstance(o, float) or f is _op.truediv else self.dtype)
                w = t._wrap
                if isinstance(o, int):
                    o = int(o)
                    k = getattr(t, "_bits", None)
                    if k and f in _names:
                        r = _tools.np_vector(_names[f], k, o, a) if swap else _tools.np_vector(_names[f], k, a, o)
                        if r is not None:
                            return ndarray(self.shape, t, r)
                return ndarray(self.shape, t, [w(f(o, x)) for x in a] if swap else [w(f(x, o)) for x in a])
        t = t or (float64 if float64 in (self.dtype, o.dtype) or f is _op.truediv else self.dtype if self.dtype.itemsize >= o.dtype.itemsize else o.dtype)
        w = t._wrap
        if self.shape == o.shape:
            sh, a, b = self.shape, self._list(), o._list()
        else:
            sh = _common(self.shape, o.shape)
            a, b = _broadcast_to(self, sh), _broadcast_to(o, sh)
        if swap:
            a, b = b, a
        k = getattr(t, "_bits", None)
        if k and f in _names:
            r = _tools.np_vector(_names[f], k, a, b)
            if r is not None:
                return ndarray(sh, t, r)
        return ndarray(sh, t, [w(f(x, y)) for x, y in zip(a, b)])

    def _red(self, f, axis):
        if axis is None:
            return f(self._list())
        axis %= len(self.shape)
        n = self.shape[axis]
        inner = _prod(self.shape[axis + 1:])
        outer = _prod(self.shape[:axis])
        d = self._list()
        r = [f([d[(o * n + k) * inner + i] for k in range(n)]) for o in range(outer) for i in range(inner)]
        return ndarray(self.shape[:axis] + self.shape[axis + 1:], self.dtype, [self.dtype._wrap(x) for x in r])

    def sum(self, axis=None):
        r = self._red(_b.sum, axis)
        return r if isinstance(r, ndarray) else int64(r) if self.dtype is bool_ else self.dtype(r)

    def max(self, axis=None):
        return self._red(_b.max, axis)

    def min(self, axis=None):
        return self._red(_b.min, axis)

    def mean(self):
        return float64(_b.sum(self._list()) / self.size)

    def all(self):
        return _b.all(self._list())

    def any(self):
        return _b.any(self._list())

    def dot(self, o):
        return self @ o

    def fill(self, v):
        self[...] = v

    def __matmul__(self, o):
        if self.ndim == 1 and o.ndim == 1:
            return (self * o).sum()
        a = self if self.ndim == 2 else self.reshape(1, -1)
        b = o if o.ndim == 2 else o.reshape(-1, 1)
        n, m, k = a.shape[0], a.shape[1], b.shape[1]
        x, y = a._list(), b._list()
        w = self.dtype._wrap
        fast = _tools.np_matmul(self.dtype._bits, x, y, n, m, k) if hasattr(self.dtype, "_bits") else None
        r = ndarray((n, k), self.dtype, fast) if fast is not None else ndarray((n, k), self.dtype, [w(_b.sum([x[i * m + q] * y[q * k + j] for q in range(m)])) for i in range(n) for j in range(k)])
        return r if self.ndim == o.ndim == 2 else r.reshape(-1)

    def __neg__(self):
        return 0 - self

    def __abs__(self):
        return ndarray(self.shape, self.dtype, [abs(x) for x in self._list()])

    def __bool__(self):
        if self.size != 1:
            raise ValueError("The truth value of an array with more than one element is ambiguous. Use a.any() or a.all()")
        return bool(self._list()[0])

    def __int__(self):
        return int(self.item())

    def __repr__(self):
        t = "" if self.dtype in (int64, float64, bool_) else f", dtype={self.dtype.__name__}"
        return "array(" + _fmt(self.tolist(), ", ", 7) + t + ")"

    def __str__(self):
        return _fmt(self.tolist(), " ", 1)


def _fmt(x, sep, pad):
    if not isinstance(x, list):
        return str(x)
    if x and isinstance(x[0], list):
        return "[" + ((sep.rstrip() + "\n") + " " * pad).join(_fmt(y, sep, pad + 1) for y in x) + "]"
    s = [str(y).removesuffix("0") if isinstance(y, float) and y == int(y) else str(y) for y in x]
    k = _b.max(map(len, s), default=0)
    return "[" + sep.join(y.rjust(k) for y in s) + "]"


for _n, _f in (("add", _op.add), ("sub", _op.sub), ("mul", _op.mul), ("floordiv", _op.floordiv), ("mod", _op.mod), ("truediv", _op.truediv),
               ("pow", _op.pow), ("and", _op.and_), ("or", _op.or_), ("xor", _op.xor), ("lshift", _op.lshift), ("rshift", _op.rshift)):
    setattr(ndarray, f"__{_n}__", lambda s, o, f=_f: s._bin(o, f))
    setattr(ndarray, f"__r{_n}__", lambda s, o, f=_f: s._bin(o, f, True))

    def _i(s, o, f=_f):
        s[...] = s._bin(o, f)
        return s
    setattr(ndarray, f"__i{_n}__", _i)
for _n in ("eq", "ne", "lt", "le", "gt", "ge"):
    setattr(ndarray, f"__{_n}__", lambda s, o, f=getattr(_op, _n): s._bin(o, f, False, bool_))


def _view(a, ix, shape):
    r = ndarray(shape, a.dtype, a._d)
    r._ix = ix
    return r


def _nest(d, sh):
    if not sh:
        return d[0]
    if len(sh) == 1:
        return _b.list(d)
    k = _prod(sh[1:])
    return [_nest(d[i * k:(i + 1) * k], sh[1:]) for i in range(sh[0])]


def _common(a, b):
    n = _b.max(len(a), len(b))
    x, y = (1,) * (n - len(a)) + a, (1,) * (n - len(b)) + b
    out = []
    for p, q in zip(x, y):
        if p != q and p != 1 and q != 1:
            raise ValueError(f"operands could not be broadcast together with shapes {_sh(a)} {_sh(b)} ")
        out.append(q if p == 1 else p)
    return tuple(out)


def _sh(s):
    return "(" + ",".join(map(str, s)) + ("," if len(s) == 1 else "") + ")"


def _broadcast_to(a, sh):
    d = a._list()
    if a.shape == sh:
        return d
    s = (1,) * (len(sh) - len(a.shape)) + a.shape
    if len(s) > len(sh) or _b.any(p != q and p != 1 for p, q in zip(s, sh)):
        raise ValueError(f"could not broadcast input array from shape {_sh(a.shape)} into shape {_sh(sh)}")
    pos, n = [0], 1
    for p, q in zip(s, sh):
        r = range(q) if p != 1 else (0,) * q
        pos = [x * p + i for x in pos for i in r]
    return _tools.np_take(d, pos)


def array(v, dtype=None, copy=True):
    if isinstance(v, ndarray):
        return v.astype(dtype) if dtype is not None else v.copy()
    sh = []
    x = v
    while isinstance(x, (_b.list, tuple, range)) or isinstance(x, ndarray):
        sh.append(len(x))
        x = x[0] if len(x) else 0
    d = [v]
    for n in sh:
        nx = []
        for y in d:
            if len(y) != n:
                raise ValueError("setting an array element with a sequence. The requested array has an inhomogeneous shape")
            nx.extend(y)
        d = nx
    if dtype is None:
        dtype = bool_ if d and _b.all(isinstance(y, bool) for y in d) else float64 if _b.any(isinstance(y, float) for y in d) or not d else int64
    t = _dt(dtype)
    if t not in (float64, bool_):
        d = [int(y) for y in d]
    return ndarray(tuple(sh), t, [t._wrap(y) for y in d])


list = _b.list
asarray = array
def zeros(shape, dtype=float): return full(shape, 0, dtype)
def ones(shape, dtype=float): return full(shape, 1, dtype)
empty = zeros


def full(shape, v, dtype=None):
    r = ndarray(shape, dtype if dtype is not None else type(v))
    r._d = [r.dtype._wrap(v)] * r.size
    return r


def zeros_like(a, dtype=None): return zeros(a.shape, dtype or a.dtype)
def ones_like(a, dtype=None): return ones(a.shape, dtype or a.dtype)
empty_like = zeros_like
def arange(*a, dtype=None): return array(_b.list(range(*a)), dtype or int64)


def eye(n, dtype=float):
    return array([[int(i == j) for j in range(n)] for i in range(n)], dtype)


identity = eye
def sum(a, axis=None): return array(a).sum(axis)
def dot(a, b): return array(a) @ array(b)
matmul = dot
def array_equal(a, b): return array(a).shape == array(b).shape and (array(a) == array(b)).all()
def any(a): return array(a).any()
def all(a): return array(a).all()


def concatenate(xs, axis=0):
    xs = [array(x) for x in xs]
    if axis:
        return concatenate([x.T for x in xs]).T
    return ndarray((_b.sum(x.shape[0] for x in xs),) + xs[0].shape[1:], xs[0].dtype, [y for x in xs for y in x._list()])


def frombuffer(b, dtype=float):
    t = _dt(dtype)
    k = t.itemsize
    return ndarray((len(b) // k,), t, [int.from_bytes(b[i:i + k], "little", signed=t.__name__[0] == "i") for i in range(0, len(b), k)])
