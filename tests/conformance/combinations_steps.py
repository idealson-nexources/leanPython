# `combinations`, `combinations_with_replacement` and `permutations` change their indices and their last tuple in place: kept tuples, copies in the middle, states given; `filter` and `map`
import copy, itertools as I, pickle, warnings
warnings.simplefilter("ignore")

for f in (I.combinations, I.combinations_with_replacement, I.permutations):
    print("--", f.__name__)
    for n in range(5):
        for r in range(6):
            pool = "abcde"[:n]
            want = list(f(pool, r))
            assert want == [tuple(x) for x in map(list, f(pool, r))] and len(set(want)) == len(want)
            print(n, r, len(want), want[:3], want[-2:])
            for k in range(min(len(want), 8) + 2):
                it = f(pool, r)
                a = list(I.islice(it, k))
                if n < 4 and r < 4: print("  ", k, it.__reduce__()[1:])
                if k < len(want):
                    c, d = copy.copy(it), pickle.loads(pickle.dumps(it))
                    rest = [x for x in c]
                    assert a + rest == want and list(d) == rest and list(it) == rest, (f, n, r, k)
    state = ((3, 1, 0, 2), (2, 3)) if f is I.permutations else (1, 2)
    it = f("abcd", 2); it.__setstate__(state); print(list(it))
    it = f("abcd", 2); next(it); kept = next(it); it.__setstate__(state); print(kept, list(it), kept)
    it = f("abcd", 2); list(it); it.__setstate__(state); print(list(it))
    print(sum(a * 3 + b for a, b in f(range(60), 2)), it.__sizeof__())

print("-- filter, map")
class T:
    def __init__(self, x): self.x = x
    def __bool__(self): print("bool", self.x); return self.x > 1
    def __repr__(self): return f"T{self.x}"
class Bad:
    def __bool__(self): raise ValueError("no truth")
values = [0, 1, "", "a", None, [], [0], (), 0.0, 2.5, T(1), T(2), {}, {1}, b"", b"x", 0j, 1j, True, False, len]
print(list(filter(None, values)) == list(filter(bool, values)))
print(list(filter(lambda x: not x, [0, 1, "", T(1)])))
it = filter(None, [0, Bad(), 5])
try: next(it)
except ValueError as e: print(e, next(it), next(it, "end"), next(it, "end"))
def gen():
    yield from (0, 3, 0)
    raise KeyError("in the generator")
for f in (filter(None, gen()), map(str, gen()), map(lambda a, b: (a, b), gen(), "xyz")):
    try:
        for x in f: print(x)
    except KeyError as e: print("KeyError", e, next(f, "end"))
class Count:
    n = 0
    def __iter__(self): return self
    def __next__(self):
        self.n += 1
        if self.n > 4: raise StopIteration
        return self.n % 2
c = Count(); print(list(filter(None, c)), c.n, list(map(abs, Count())), list(map(max, Count(), [5, 0, 7])))
it = iter([1, 2, 3, 4, 5]); print(list(map(lambda a, b: a * b, it, it)), next(it, "end"))
try: list(filter(5, [1]))
except TypeError as e: print(e)
