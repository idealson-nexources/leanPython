"""Counters, gauges, histograms and summaries in memory, with their text for Prometheus, as prometheus_client gives it.
`tests/replacements/other_subset.py` compares the two. Missing: Info, Enum, collectors of one's own, the metrics of the process that the
package puts in REGISTRY, several processes, servers. Names with other characters than letters, digits, `_` and `:` raise NotImplementedError."""
import functools as _ft
import re as _re
import time as _time
from _thread import allocate_lock as _lock

CONTENT_TYPE_PLAIN_0_0_4 = "text/plain; version=0.0.4; charset=utf-8"
CONTENT_TYPE_PLAIN_1_0_0 = CONTENT_TYPE_LATEST = "text/plain; version=1.0.0; charset=utf-8"
_INF = float("inf")
_NAMES = {"counter": ("_total", "_created"), "summary": ("_sum", "_count", "_created"), "histogram": ("_bucket", "_sum", "_count", "_created"), "gauge": ()}


def _refuse(what):
    raise NotImplementedError(f"prometheus_client (the replacement of LeanPython): {what}")


def __getattr__(name):
    if name in ("Info", "Enum", "Metric", "ProcessCollector", "PlatformCollector", "GCCollector", "MetricsHandler", "make_wsgi_app", "make_asgi_app", "start_http_server",
                "start_wsgi_server", "write_to_textfile", "push_to_gateway", "pushadd_to_gateway", "delete_from_gateway", "enable_created_metrics", "disable_created_metrics"):
        _refuse(name)
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


class DuplicateTimeseries(ValueError):
    pass


class CollectorRegistry:
    def __init__(self, auto_describe=False, target_info=None, support_collectors_without_names=False):
        if target_info:
            _refuse("target_info")
        self._metrics, self._names = {}, {}

    def register(self, collector):
        if not isinstance(collector, _Metric):
            _refuse("a collector of one's own")
        names = [collector._name + s for s in ("", *_NAMES[collector._type])]
        if again := {n for n in names if n in self._names}:
            raise DuplicateTimeseries(f"Duplicated timeseries in CollectorRegistry: {again}")
        self._names |= dict.fromkeys(names, collector)
        self._metrics[collector] = names

    def unregister(self, collector):
        for n in self._metrics.pop(collector):
            del self._names[n]

    def collect(self): _refuse("collect")
    def restricted_registry(self, names): _refuse("restricted_registry")

    def get_sample_value(self, name, labels=None):
        for m in self._metrics:
            for n, l, v in m._samples():
                if n == name and l == (labels or {}):
                    return v
        return None


REGISTRY = CollectorRegistry()


class _Block:
    """A context manager that decorates functions too."""
    def __init__(self, enter, leave):
        self._enter, self._leave = enter, leave

    def __enter__(self):
        self._at = self._enter()
        return self

    def __exit__(self, kind, value, traceback):
        self._leave(self._at, value)
        return False

    def __call__(self, f):
        @_ft.wraps(f)
        def wrapped(*args, **kw):
            with _Block(self._enter, self._leave):
                return f(*args, **kw)
        return wrapped


def _timer(give):
    return _Block(_time.perf_counter, lambda t, _: give(max(_time.perf_counter() - t, 0)))


class _Metric:
    _reserved = None

    def __init__(self, name, documentation, labelnames=(), namespace="", subsystem="", unit="", registry=REGISTRY, **kw):
        self._prepare(**kw)
        if not name:
            raise ValueError("Metric name should not be empty")
        name = "".join([p + "_" for p in (namespace, subsystem) if p]) + name
        if self._type == "counter":
            name = name.removesuffix("_total")
        if unit and not name.endswith("_" + unit):
            name += "_" + unit
        self._name, self._doc, self._labels, self._values = name, documentation, tuple(labelnames), None
        for l in self._labels:
            if not l:
                raise ValueError("label name cannot be empty")
            if l.startswith("__") or l == self._reserved:
                raise ValueError("Reserved label metric name: " + l)
            if not _re.fullmatch("[a-zA-Z_][a-zA-Z0-9_]*", l):
                _refuse(f"the label name {l!r}")
        if again := sorted({l for l in self._labels if self._labels.count(l) > 1}):
            raise ValueError(f"Duplicate label names: {again!r}")
        if not name:
            raise ValueError("metric name cannot be empty")
        if not _re.fullmatch("[a-zA-Z_:][a-zA-Z0-9_:]*", name):
            _refuse(f"the metric name {name!r}")
        if not isinstance(documentation, str):
            _refuse("a documentation that is not a string")
        self._children = {}
        if not self._labels:
            self._reset()
        if registry:
            registry.register(self)

    def __str__(self): return f"{self._type}:{self._name}"
    def __repr__(self): return f"prometheus_client.metrics.{type(self).__name__}({self._name})"
    def describe(self): _refuse("describe")
    collect = describe

    def _prepare(self):
        pass

    def _check(self):
        if self._labels and self._values is None:
            raise ValueError(f"{self._type} metric is missing label values")

    def labels(self, *labelvalues, **labelkwargs):
        if not self._labels:
            raise ValueError(f"No label names were set when constructing {self}")
        if self._values is not None:
            raise ValueError(f"{self} already has labels set ({dict(zip(self._labels, self._values))}); can not chain calls to .labels()")
        if labelvalues and labelkwargs:
            raise ValueError("Can't pass both *args and **kwargs")
        if labelkwargs:
            if sorted(labelkwargs) != sorted(self._labels):
                raise ValueError("Incorrect label names")
            labelvalues = [labelkwargs[l] for l in self._labels]
        elif len(labelvalues) != len(self._labels):
            raise ValueError("Incorrect label count")
        v = tuple(map(str, labelvalues))
        if v not in self._children:
            c = object.__new__(type(self))
            c.__dict__.update(self.__dict__, _values=v, _children=None)
            c._reset()
            self._children.setdefault(v, c)
        return self._children[v]

    def remove(self, *labelvalues):
        if not self._labels:
            raise ValueError(f"No label names were set when constructing {self}")
        if len(labelvalues) != len(self._labels):
            raise ValueError(f"Incorrect label count (expected {len(self._labels)}, got {labelvalues})")
        self._children.pop(tuple(map(str, labelvalues)), None)

    def clear(self):
        if self._labels:
            self._children = {}

    def _samples(self):
        for m in list(self._children.values()) if self._labels else (self,):
            for suffix, extra, v in m._own():
                yield self._name + suffix, {**dict(zip(m._labels, m._values or ())), **extra}, v


class _Value:
    """One number of a metric (`MutexValue` of the package): programs read `metric._value.get()`."""
    def __init__(self):
        self._value, self._lock = 0.0, _lock()

    def inc(self, amount):
        with self._lock:
            self._value += amount

    def set(self, value, timestamp=None):
        with self._lock:
            self._value = value

    def get(self):
        with self._lock:
            return self._value

    def get_exemplar(self): return None
    def set_exemplar(self, exemplar): _refuse("exemplars")


class Counter(_Metric):
    _type = "counter"

    def _reset(self):
        self._value, self._created = _Value(), _time.time()

    def reset(self):
        self._check()
        self._value.set(0)
        self._created = _time.time()

    def inc(self, amount=1, exemplar=None):
        self._check()
        if amount < 0:
            raise ValueError("Counters can only be incremented by non-negative amounts.")
        if exemplar:
            _refuse("exemplars")
        self._value.inc(amount)

    def count_exceptions(self, exception=Exception):
        self._check()
        return _Block(lambda: None, lambda _, value: self.inc() if isinstance(value, exception) else None)

    def _own(self):
        return [("_total", {}, self._value.get()), ("_created", {}, self._created)]


class Gauge(_Metric):
    _type = "gauge"

    def _prepare(self, multiprocess_mode="all"):
        if multiprocess_mode != "all":
            _refuse("multiprocess_mode")

    def _reset(self):
        self._value = _Value()

    def inc(self, amount=1):
        self._check()
        self._value.inc(amount)

    def dec(self, amount=1):
        self._check()
        self._value.inc(-amount)

    def set(self, value):
        self._check()
        self._value.set(float(value))

    def set_to_current_time(self):
        self.set(_time.time())

    def set_function(self, f):
        self._check()
        self._own = lambda: [("", {}, float(f()))]

    def track_inprogress(self):
        self._check()
        return _Block(self.inc, lambda *_: self.dec())

    def time(self):
        return _timer(self.set)

    def _own(self):
        return [("", {}, self._value.get())]


class Histogram(_Metric):
    _type, _reserved = "histogram", "le"
    DEFAULT_BUCKETS = (.005, .01, .025, .05, .075, .1, .25, .5, .75, 1.0, 2.5, 5.0, 7.5, 10.0, _INF)

    def _prepare(self, buckets=DEFAULT_BUCKETS):
        b = [float(x) for x in buckets]
        if any(x != x for x in b):
            raise ValueError("Buckets must not contain NaN")
        if any(not x < y for x, y in zip(b, b[1:])):
            raise ValueError("Buckets not in strictly increasing order")
        if b and b[-1] != _INF:
            b.append(_INF)
        if len(b) < 2:
            raise ValueError("Must have at least two buckets")
        self._upper_bounds = b

    def _reset(self):
        self._buckets, self._sum, self._created = [_Value() for _ in self._upper_bounds], _Value(), _time.time()

    def observe(self, amount, exemplar=None):
        self._check()
        if exemplar:
            _refuse("exemplars")
        self._sum.inc(amount)
        self._buckets[next((i for i, b in enumerate(self._upper_bounds) if amount <= b), -1)].inc(1)

    def time(self):
        return _timer(self.observe)

    def _own(self):
        n, out = 0.0, []
        for b, c in zip(self._upper_bounds, self._buckets):
            n += c.get()
            out.append(("_bucket", {"le": _number(b)}, n))
        return [*out, ("_count", {}, n), ("_sum", {}, self._sum.get()), ("_created", {}, self._created)]


class Summary(_Metric):
    _type, _reserved = "summary", "quantile"

    def _reset(self):
        self._count, self._sum, self._created = _Value(), _Value(), _time.time()

    def observe(self, amount):
        self._check()
        self._count.inc(1)
        self._sum.inc(amount)

    def time(self):
        return _timer(self.observe)

    def _own(self):
        return [("_count", {}, self._count.get()), ("_sum", {}, self._sum.get()), ("_created", {}, self._created)]


def _number(v):
    v = float(v)
    if v != v or v in (_INF, -_INF):
        return "NaN" if v != v else "+Inf" if v > 0 else "-Inf"
    s = repr(v)
    dot = s.find(".")
    if v > 0 and dot > 6:  # as the package does, which also takes the zeros of the mantissa away
        return f"{f'{s[0]}.{s[1:dot]}{s[dot + 1:]}'.rstrip('0.')}e+{dot - 1:02d}"
    return s


def _escape(s):
    return s.replace("\\", "\\\\").replace("\n", "\\n")


def generate_latest(registry=REGISTRY, escaping="underscores"):
    if escaping != "underscores":
        _refuse("escaping")
    out = []
    for m in registry._metrics:
        created = []
        name = m._name + "_total" * (m._type == "counter")
        out.append(f"# HELP {name} {_escape(m._doc)}\n# TYPE {name} {m._type}\n")
        for n, labels, v in m._samples():
            l = ",".join([f'{k}="{q}"' for k, x in sorted(labels.items()) for q in [_escape(x).replace(chr(34), chr(92) + chr(34))]])
            (created if n == m._name + "_created" else out).append(n + (l and "{" + l + "}") + f" {_number(v)}\n")
        if created:
            out += [f"# HELP {m._name}_created {_escape(m._doc)}\n# TYPE {m._name}_created gauge\n", *created]
    return "".join(out).encode()
