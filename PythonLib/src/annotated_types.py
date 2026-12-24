"""Metadata for `typing.Annotated`."""
import dataclasses as _dc
from typing import Any as _Any

_meta = _dc.dataclass(frozen=True, slots=True)


class BaseMetadata:
    __slots__ = ()


@_meta
class Gt(BaseMetadata):
    gt: _Any


@_meta
class Ge(BaseMetadata):
    ge: _Any


@_meta
class Lt(BaseMetadata):
    lt: _Any


@_meta
class Le(BaseMetadata):
    le: _Any


@_meta
class MultipleOf(BaseMetadata):
    multiple_of: _Any


@_meta
class MinLen(BaseMetadata):
    min_length: int


@_meta
class MaxLen(BaseMetadata):
    max_length: int


class GroupedMetadata:
    """Metadata that stands for several others: iterating over it gives them."""

    def __iter__(self):
        raise NotImplementedError


@_meta
class Interval(GroupedMetadata):
    gt: _Any = None
    ge: _Any = None
    lt: _Any = None
    le: _Any = None

    def __iter__(self):
        for c, v in (Gt, self.gt), (Ge, self.ge), (Lt, self.lt), (Le, self.le):
            if v is not None:
                yield c(v)


@_meta
class Len(GroupedMetadata):
    min_length: int = 0
    max_length: int | None = None

    def __iter__(self):
        if self.min_length > 0:
            yield MinLen(self.min_length)
        if self.max_length is not None:
            yield MaxLen(self.max_length)


@_meta
class Timezone(BaseMetadata):
    tz: _Any


@_meta
class Unit(BaseMetadata):
    unit: str


@_dc.dataclass(frozen=True, slots=True, repr=False)
class Predicate(BaseMetadata):
    func: _Any

    def __repr__(self):
        f = self.func
        if getattr(f, "__name__", "<lambda>") == "<lambda>":
            return f"{type(self).__name__}({f!r})"
        if isinstance(f, type(len)) and (me := getattr(f, "__self__", None)) and getattr(me, "__name__", None):
            return f"{type(self).__name__}({me.__name__}.{f.__name__})"
        return f"{type(self).__name__}({getattr(f, '__qualname__', None) or repr(f)})"

    def __call__(self, v):
        return self.func(v)


@_dc.dataclass(frozen=True, slots=True, repr=False)
class Not(BaseMetadata):
    func: _Any

    def __call__(self, v):
        return not self.func(v)
