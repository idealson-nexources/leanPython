# itertools.groupby: groups used in every order, and iterators, keys and comparisons that come back to the same groupby.
import copy, itertools, pickle, warnings
warnings.simplefilter("ignore")
G = itertools.groupby
nan = float("nan")
for xs in "aabbbca", [1, 1.0, True, 2, "2", b"2"], [nan, nan, 0.0, -0.0, float("nan")], [None, None, (), (), [], [], {1}, {1}], [1j, 1 + 0j, 1], [], [10**30, 10**30, 1]:
    print([(k, list(g)) for k, g in G(xs)], [k for k, g in G(xs)])
print([(k, "".join(g)) for k, g in G("aAbBBc", str.lower)], [(k, list(g)) for k, g in G([3, 1, 2, 4], lambda x: x % 2 or None)])
# a group is over once the next one has begun
it = G("aaabbb"); k, a = next(it); print(next(a)); l, b = next(it); print(k, l, list(a), next(b), list(a), list(b), list(b), list(it))
# half used, then the rest passed over
print([(k, next(g), next(g, None)) for k, g in G("aaaabccc")])


class Back:
    """an iterator that uses a group, or the groupby itself, while it is asked"""
    def __init__(self, xs, what): self.xs, self.what, self.n = iter(xs), what, 0
    def __iter__(self): return self
    def __next__(self):
        self.n += 1
        if self.n == 3: self.what()
        return next(self.xs)


def show(f):
    try: return f()
    except Exception as e: return type(e).__name__, str(e)


for name in "group", "parent":
    out = []; back = Back("aaaabbcc", lambda: out.append(show(lambda: next(group if name == "group" else it))))
    it = G(back); key, group = next(it)
    print(name, show(lambda: list(group)), [str(x)[:3] if isinstance(x, str) else x[0] for x in out], [(k, list(g)) for k, g in it])
# the key function uses the group
seen = []
def key(x):
    seen.append(x)
    if len(seen) == 3: seen.append(next(group))
    return x
it = G("aaaabb", key); k, group = next(it); print(list(group), seen, [(k, list(g)) for k, g in it])


class K:
    def __init__(self, v): self.v = v
    def __repr__(self): return f"K{self.v}"
    def __eq__(self, o):
        if self.v == 9: raise ValueError("no")
        log.append((self.v, o.v)); return self.v == o.v
log = []; ks = [K(1), K(1), K(2), K(2)]
print([(k, list(g)) for k, g in G(ks)], log)
it = G([K(9), K(1)]); k, g = next(it); print(next(g), show(lambda: next(g)), show(lambda: next(g)), show(lambda: next(it)))
# an error of the source, and what comes after it
def bad():
    yield 1; yield 1; raise KeyError("end")
it = G(bad()); k, g = next(it); print(next(g), next(g), show(lambda: next(g)), list(g), list(it))
it = G("aabbb"); next(it); k, g = next(it); next(g)
print([(k, list(h)) for k, h in copy.copy(it)], list(g)); it = G("aabbb"); print([(k, list(g)) for k, g in pickle.loads(pickle.dumps(it))])
