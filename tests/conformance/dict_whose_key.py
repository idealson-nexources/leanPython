# Which text a dict has for a key: the very one that it was given first, also when another dict made just before had an equal one at the same place.
import json, pickle
def new(s): return "".join(list(s))          # an equal text, another object
def own(d, ks): return all(a is b for a, b in zip(d, ks, strict=True))
class A: pass
for n in (2, 5, 9, 31):
    for turn in range(4):
        ks = [new("key %d" % i) for i in range(n)]
        d = {}
        for k in ks: d[k] = turn
        u = {}; u.update(d); v = dict(d); w = {**d}; x = d | {}; y = dict([(k, 1) for k in ks]); z = {k: 1 for k in ks}
        def kw(**k): return k
        c = kw(**d); a = A(); vars(a).update(d)
        s = A(); [setattr(s, k, 1) for k in ks]; t = A(); [setattr(t, k, 1) for k in ks]
        print(n, *[own(e, ks) for e in (d, u, v, w, x, y, z, c, vars(a))], own(vars(s), vars(t)), end=" ")
        two = {ks[0]: 1, ks[1]: 2}; again = {new("key 0"): 1, ks[1]: 2}
        print(own(two, ks[:2]), own(again, ks[:2]), list(two) == list(again), end=" ")
        d[new("key 1")] = 5; del d[new("key 0")]; d[k0 := new("key 0")] = 6
        print(own(d, ks[1:] + [k0]))
text = '[{"a b": 1, "c d": 2}, {"a b": 3, "c d": 4}, {"a b": 5, "e": 6}]'
one, two = json.loads(text), json.loads(text)
print(own(one[0], list(one[1])), next(iter(one[0])) is next(iter(one[2])), next(iter(one[0])) is next(iter(two[0])), one == two)
ks = [new("k%d x" % i) for i in range(6)]; ds = pickle.loads(pickle.dumps([dict.fromkeys(ks, i) for i in range(3)]))
print(own(ds[0], list(ds[1])), own(ds[0], ks), own(dict.fromkeys(ks), ks))
