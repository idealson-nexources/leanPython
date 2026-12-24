# The views of an OrderedDict have classes of their own
import collections.abc
for d in collections.OrderedDict({1: 2}), type("S", (collections.OrderedDict,), {})({1: 2}):
    for v in d.keys(), d.values(), d.items(): print(v, type(v), type(v).__mro__, type(iter(v)), type(reversed(v)))
import copy, pickle, operator
a, b = collections.OrderedDict({1: 2, 3: 4}), collections.OrderedDict({3: 4, 1: 2})
print(a.keys() == b.keys(), a.items() == b.items(), a.keys() & {1}, a.items() - {(1, 2)}, {1} | a.keys(), a.keys() == {1, 3}, {1: 0, 3: 0}.keys() == a.keys(), a.keys() <= b.keys(), a.values() == a.values())
print(1 in a.keys(), (1, 2) in a.items(), 4 in a.values(), len(a.values()), a.keys().isdisjoint([5]), a.keys().mapping, sorted(a.items()), dict(a.items()), list(a.values()), max(a.keys()), [*a.items()], {**a})
for v in a.keys(), a.values(), a.items():
    for f in copy.copy, copy.deepcopy, pickle.dumps, hash, lambda x: type(x)(), lambda x: x[0], lambda x: setattr(x, "z", 1), lambda x: x.__dict__, lambda x: x < 1, lambda x: iter(x).__reduce__(), lambda x: reversed(x).__length_hint__(), lambda x: type("T", (type(x),), {}):
        try: r = f(v); print(type(v).__name__, r if f is not hash else "hash")
        except Exception as e: print(type(v).__name__, type(e).__name__, e)
k, *r = a.keys(); print(k, r, isinstance(a.keys(), collections.abc.KeysView), isinstance(a.items(), collections.abc.ItemsView), isinstance(a.keys(), collections.abc.Set))
it = iter(a.items()); next(it); a[9] = 1
try: next(it)
except RuntimeError as e: print(e)
for k, v in b.items(): print(k, v)
print(repr(a.keys()), str(a.items()), a.values().__sizeof__() > 0, dir(a.keys()) == dir({}.keys()))
import types
v = {1: 2}.values(); print(hash(v) == hash(v), {}.keys().__hash__, {}.items().__hash__)
print(types.MappingProxyType({1: 2}), str(types.MappingProxyType([1])) if 0 else "")
import collections
o = collections.OrderedDict(a=1); o["me"] = o.items(); print(o)
o = collections.OrderedDict(a=1); o["me"] = o; print(o.values(), str(o.items()), f"{o.keys()}", "%s" % o.keys())
print(str(types.MappingProxyType(o)), repr(types.MappingProxyType(collections.OrderedDict(b=2))), format(types.MappingProxyType(collections.OrderedDict(b=2))))
class D(dict):
    def __str__(self): return "mine"
print(types.MappingProxyType(D()), repr(types.MappingProxyType(D())))
print(len({v: 1, o.values(): 2}))
