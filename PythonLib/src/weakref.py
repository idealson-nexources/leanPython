"""Weak references (objects are kept alive: the runtime does not expose finalisation)."""
from collections.abc import MutableMapping, MutableSet


class ref:
    def __init__(self, obj, callback=None):
        self._o = obj

    def __call__(self):
        return self._o

    def __eq__(self, o):
        return isinstance(o, ref) and self._o == o._o

    def __hash__(self):
        return hash(self._o)

    def __class_getitem__(cls, item):
        from types import GenericAlias
        return GenericAlias(cls, item)


ReferenceType = WeakMethod = ref


def proxy(obj, callback=None):
    return obj


class WeakKeyDictionary(dict):
    pass


class WeakValueDictionary(dict):
    pass


class WeakSet(set):
    pass


class finalize:
    def __init__(self, obj, func, /, *a, **k):
        self._f = (func, a, k)
        self.alive = True

    def __call__(self):
        if self.alive:
            self.alive = False
            f, a, k = self._f
            return f(*a, **k)

    def detach(self):
        self.alive = False
