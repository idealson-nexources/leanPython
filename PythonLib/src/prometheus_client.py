"""In-process metrics with the Prometheus text exposition format."""
import time as _time
import functools as _ft

CONTENT_TYPE_LATEST = "text/plain; version=0.0.4; charset=utf-8"


class CollectorRegistry:
    def __init__(self, auto_describe=True):
        self._metrics = {}

    def register(self, m):
        if m._name in self._metrics:
            raise ValueError(f"Duplicated timeseries in CollectorRegistry: {{'{m._name}'}}")
        self._metrics[m._name] = m

    def unregister(self, m):
        del self._metrics[m._name]

    def get_sample_value(self, name, labels=None):
        for m in self._metrics.values():
            for n, l, v in m._samples():
                if n == name and l == (labels or {}):
                    return v
        return None


REGISTRY = CollectorRegistry()


class _Timer:
    def __init__(self, f):
        self._f = f

    def __enter__(self):
        self._t = _time.perf_counter()
        return self

    def __exit__(self, *a):
        self._f(max(0, _time.perf_counter() - self._t))

    def __call__(self, g):
        @_ft.wraps(g)
        def w(*a, **k):
            with _Timer(self._f):
                return g(*a, **k)
        return w


class _Metric:
    def __init__(self, name, documentation, labelnames=(), namespace="", subsystem="", unit="", registry=REGISTRY, **kw):
        name = "_".join(p for p in (namespace, subsystem, name, unit) if p)
        self._name = name.removesuffix("_total") if self._type == "counter" else name
        self._doc, self._labels, self._kw = documentation, tuple(labelnames), kw
        self._children = {}
        self._values = {}
        self._reset(**kw)
        if registry is not None:
            registry.register(self)

    def labels(self, *values, **kw):
        v = tuple(str(kw[n]) for n in self._labels) if kw else tuple(map(str, values))
        if len(v) != len(self._labels):
            raise ValueError("Incorrect label count")
        if v not in self._children:
            c = object.__new__(type(self))
            c._name, c._doc, c._labels, c._values = self._name, self._doc, (), dict(zip(self._labels, v))
            c._reset(**self._kw)
            self._children[v] = c
        return self._children[v]

    def _samples(self):
        for m in self._children.values() if self._labels else (self,):
            for suffix, extra, v in m._own():
                yield self._name + suffix, {**m._values, **extra}, v


class _Cell:
    def __init__(self):
        self.v = 0.0

    def get(self):
        return self.v


class Counter(_Metric):
    _type = "counter"

    def _reset(self):
        self._value, self._t = _Cell(), _time.time()

    def inc(self, amount=1, exemplar=None):
        if amount < 0:
            raise ValueError("Counters can only be incremented by non-negative amounts.")
        self._value.v += amount

    def _own(self):
        return [("_total", {}, self._value.v), ("_created", {}, self._t)]


class Gauge(_Metric):
    _type = "gauge"

    def _reset(self, multiprocess_mode=None):
        self._value = _Cell()

    def inc(self, amount=1):
        self._value.v += amount

    def dec(self, amount=1):
        self._value.v -= amount

    def set(self, v):
        self._value.v = float(v)

    def set_to_current_time(self):
        self.set(_time.time())

    def time(self):
        return _Timer(self.set)

    def _own(self):
        return [("", {}, self._value.v)]


class Histogram(_Metric):
    _type = "histogram"
    DEFAULT_BUCKETS = (.005, .01, .025, .05, .075, .1, .25, .5, .75, 1.0, 2.5, 5.0, 7.5, 10.0, float("inf"))

    def _reset(self, buckets=DEFAULT_BUCKETS):
        b = [float(x) for x in buckets]
        if b != sorted(b):
            raise ValueError("Buckets not in sorted order")
        if b[-1] != float("inf"):
            b.append(float("inf"))
        self._bounds, self._counts, self._sum, self._t = b, [0.0] * len(b), _Cell(), _time.time()

    def observe(self, v, exemplar=None):
        self._sum.v += v
        for i, b in enumerate(self._bounds):
            if v <= b:
                self._counts[i] += 1
                break

    def time(self):
        return _Timer(self.observe)

    def _own(self):
        n = 0.0
        out = []
        for b, c in zip(self._bounds, self._counts):
            n += c
            out.append(("_bucket", {"le": _num(b)}, n))
        return out + [("_count", {}, n), ("_sum", {}, self._sum.v), ("_created", {}, self._t)]


class Summary(_Metric):
    _type = "summary"

    def _reset(self):
        self._n, self._sum, self._t = _Cell(), _Cell(), _time.time()

    def observe(self, v):
        self._n.v += 1
        self._sum.v += v

    def time(self):
        return _Timer(self.observe)

    def _own(self):
        return [("_count", {}, self._n.v), ("_sum", {}, self._sum.v), ("_created", {}, self._t)]


def _num(v):
    return "+Inf" if v == float("inf") else "-Inf" if v == float("-inf") else "NaN" if v != v else repr(float(v))


def generate_latest(registry=REGISTRY):
    out = []
    for m in registry._metrics.values():
        groups = {}
        for n, l, v in m._samples():
            groups.setdefault(n.endswith("_created") and m._type != "gauge", []).append((n, l, v))
        for created, ss in groups.items():
            name = m._name + ("_created" if created else "_total" if m._type == "counter" else "")
            out.append(f"# HELP {name} {m._doc}\n# TYPE {name} {'gauge' if created else m._type}\n")
            for n, l, v in ss:
                lab = "{" + ",".join(f'{k}="{x}"' for k, x in l.items()) + "}" if l else ""
                out.append(f"{n}{lab} {_num(v)}\n")
        if not groups:
            name = m._name + ("_total" if m._type == "counter" else "")
            out.append(f"# HELP {name} {m._doc}\n# TYPE {name} {m._type}\n")
    return "".join(out).encode()
