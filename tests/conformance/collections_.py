l = [3, 1, 2]; l.sort(); print(l, sorted(l, reverse=True), sorted("bca", key=lambda c: -ord(c)), l.index(2), l.count(1))
l.insert(0, 9); l.remove(1); l.extend([7, 8]); l += (5,); print(l, l.pop(), l.pop(0), l[::-1], l * 2, l[-1])
l[1:3] = [10, 11, 12]; print(l); del l[0]; del l[::2]; print(l); l.reverse(); l.clear(); print(l)
m = [[0] * 2 for _ in range(2)]; m[0][1] = 5; print(m, [x for r in m for x in r], m == [[0, 5], [0, 0]])
a = [1]; a.append(a); print(a); c = [1, [2]]; d = c.copy(); d[1].append(3); print(c, d is c)
d = {"a": 1, "b": 2}; d["c"] = 3; print(d, d.get("z"), d.get("z", 0), d.pop("a"), d.pop("q", None), list(d), d.keys(), d.values(), d.items())
d.update(e=5); d.update({"b": 9}); d.setdefault("l", []).append(1); print(d, "b" in d, len(d), d | {"n": 1}, {**d, "b": 0})
del d["l"]; print({k: v for k, v in d.items() if v > 3}, dict([(1, 2)]), dict(zip("ab", [1, 2])), dict.fromkeys("ab", 0), d == dict(d), d.popitem())
print({1: "a", 1.0: "b", True: "c"}, {(1, 2): 3}[(1, 2)], list(reversed({"x": 1, "y": 2})), d.keys() & {"b"}, sorted(d.keys() | {"q"}))
s = {3, 1, 2}; s.add(4); s.discard(9); s.remove(1); print(s, s | {5}, s & {2, 3}, s - {2}, s ^ {2, 9}, {2} <= s, s.isdisjoint({7}), len(s), 2 in s, set(), frozenset([1, 2]))
print({frozenset([1]): 1}[frozenset([1])], {1, 2} == {2, 1}, s.union([8], [9]), s.issuperset([2]))
t = (1, 2, 3); print(t + (4,), t[1:], t * 2, t.index(2), (1,), (), t < (1, 3), hash(t) == hash((1, 2, 3)), len(t))
print(list(range(10, 0, -3)), range(5), range(1, 10, 2)[2], 5 in range(10), len(range(0, 10, 3)), range(3) == range(0, 3), list(reversed(range(3))), range(10)[2:5])
print(list(enumerate("ab", 1)), list(zip([1, 2], [3, 4], strict=True)), list(map(lambda a, b: a + b, [1, 2], [3, 4])), list(filter(None, [0, 1, 2])), any([]), all([]))
z = zip(*[(1, 2), (3, 4)]); print(list(z), list(z), type(z).__name__, iter([1]).__next__(), next(iter([]), "dflt"))
try:
    for k in d: d[k + "x"] = 1
except RuntimeError as e: print(e)
try: {[]: 1}
except TypeError as e: print(e)
first, *mid, last = range(5); print(first, mid, last, [*range(2), *"ab"], {*[1], 2}, print)
from collections import defaultdict, Counter, OrderedDict, deque, namedtuple, ChainMap
dd = defaultdict(list); dd["a"].append(1); print(dd, dd["b"], len(dd))
c = Counter("abracadabra"); print(c, c.most_common(2), c["z"], c + Counter("a"), sorted(c.elements())[:3], c.total())
q = deque([1, 2, 3], maxlen=3); q.append(4); q.appendleft(0); print(q, q.popleft(), q[0], len(q)); q.rotate(1); print(q)
Pt = namedtuple("Pt", "x y"); p = Pt(1, y=2); print(p, p.x, p[1], p._replace(x=5), p._asdict(), p == (1, 2), Pt._fields); x, y = p
o = OrderedDict(a=1, b=2); o.move_to_end("a"); print(list(o), ChainMap({"a": 1}, {"b": 2})["b"])
big = {i: i * i for i in range(20000)}; print(len(big), big[19999], sum(big.values()))
bs = set(range(20000)); print(sum(1 for i in range(40000) if i in bs))
