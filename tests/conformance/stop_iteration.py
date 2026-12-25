# A `StopIteration` that comes from the function or the source of an iterator: who sees it, and with which value.
import itertools as I, functools, operator, collections
def stop(*a): raise StopIteration(5)
def g5():
    return 5
    yield
class U:
    def __iter__(self): return self
    def __next__(self): raise StopIteration(5)
class K:
    def __bool__(self): raise StopIteration(6)
    def __eq__(self, o): raise StopIteration(7)
    __hash__ = object.__hash__
def yf(x):
    r = yield from x
    print("result", r, end=" ")
mk = {
 "map": lambda: map(stop, [1, 2]), "map2": lambda: map(stop, [1], [2]), "filter": lambda: filter(stop, [1]), "filterb": lambda: filter(None, [K()]), "filterfalse": lambda: I.filterfalse(stop, [1]),
 "accumulate": lambda: I.accumulate([1, 2, 3], stop), "starmap": lambda: I.starmap(stop, [(1,)]), "takewhile": lambda: I.takewhile(stop, [1]), "dropwhile": lambda: I.dropwhile(stop, [1]),
 "groupby": lambda: I.groupby([1, 2], stop), "enumU": lambda: enumerate(U()), "enumg": lambda: enumerate(g5()), "zipU": lambda: zip(U()), "zipg": lambda: zip([1], g5()), "zipstrict": lambda: zip([1], g5(), strict=True), "zipstrict2": lambda: zip(U(), [1], strict=True),
 "mapU": lambda: map(int, U()), "mapg": lambda: map(int, g5()), "filterU": lambda: filter(int, U()), "filterg": lambda: filter(int, g5()), "chainU": lambda: I.chain(U(), [1]), "chaing": lambda: I.chain(g5(), [1]), "chainfi": lambda: I.chain.from_iterable(g5()),
 "chainm": lambda: I.chain(map(stop, [1]), [2]), "isliceU": lambda: I.islice(U(), 3), "isliceg": lambda: I.islice(g5(), 1, 3), "cycleU": lambda: I.islice(I.cycle(U()), 3), "cycleg": lambda: I.cycle(g5()), "teeU": lambda: I.tee(U())[0], "teeg": lambda: I.tee(g5())[0], "zlU": lambda: I.zip_longest(U(), [1]), "zlg": lambda: I.zip_longest([1], g5()),
 "pairwiseU": lambda: I.pairwise(U()), "pairwiseg": lambda: I.pairwise(g5()), "batchedU": lambda: I.batched(U(), 2), "batchedg": lambda: I.batched(g5(), 2), "compressU": lambda: I.compress(U(), [1]), "compressg": lambda: I.compress([1], g5()), "accU": lambda: I.accumulate(U()), "accg": lambda: I.accumulate(g5()), "accgi": lambda: I.accumulate(g5(), initial=1), "starmapU": lambda: I.starmap(int, U()), "takeU": lambda: I.takewhile(int, U()), "dropU": lambda: I.dropwhile(int, U()), "groupU": lambda: I.groupby(U()), "groupg": lambda: I.groupby(g5()), "ffU": lambda: I.filterfalse(int, U()), "iterc": lambda: iter(stop, 1), "itereq": lambda: iter(lambda: K(), 1), "U": U, "g5": g5, "compressK": lambda: I.compress([1], [K()]), "takeK": lambda: I.takewhile(lambda x: K(), [1]), "reversed": lambda: reversed(type("S", (), dict(__len__=lambda s: 2, __getitem__=stop))()), "getitem": lambda: iter(type("S", (), dict(__getitem__=stop))()), "nest": lambda: enumerate(map(lambda x: x, filter(stop, [1]))),
 "groupeq": lambda: I.groupby([K(), K()]), "count": lambda: I.starmap(stop, I.repeat((1,), 2)), "genmap": lambda: (x for x in map(stop, [1])), "product": lambda: map(stop, I.product([1], [2])), "permut": lambda: I.permutations(map(stop, [1])),
}
def t(n, f):
    try: r = f()
    except BaseException as e: r = type(e).__name__, getattr(e, "value", str(e))
    if type(r) is tuple and r and type(r[0]) is str and r[0] == "RuntimeError": r = r[0]
    print(n, __import__("re").sub("0x[0-9a-f]+", "", repr(r)), end=" | ")
use = {
 "next": lambda m: next(m()), "__next__": lambda m: m().__next__(), "default": lambda m: next(m(), "dflt"), "list": lambda m: list(m()), "for": lambda m: [x for x in m()], "tuple": lambda m: tuple(m()), "sum": lambda m: sum(m()), "sorted": lambda m: len(sorted(m())),
 "set": lambda m: len(set(m())), "dict": lambda m: dict(m()), "join": lambda m: "".join(m()), "extend": lambda m: [*m()], "in": lambda m: 9 in m(), "unpack": lambda m: (lambda *a: len(a))(*m()), "yf": lambda m: len(list(yf(m()))), "max": lambda m: max(m(), default=0), "any": lambda m: any(m()), "all": lambda m: all(m()),
 "reduce": lambda m: functools.reduce(operator.add, m(), 0), "deque": lambda m: len(collections.deque(m())), "bytes": lambda m: bytes(m()), "count": lambda m: operator.countOf(m(), 3), "fromkeys": lambda m: len(dict.fromkeys(m())), "assign": lambda m: exec("a, = m()", {"m": m}), "slice": lambda m: exec("l = [1]; l[:] = m()", {"m": m}), "twice": lambda m: (lambda i: (list(i), list(i)))(m()),
 "zip": lambda m: list(zip(m(), [1])), "enum": lambda m: next(enumerate(m())), "chain": lambda m: len(list(I.chain(m(), [1]))), "updated": lambda m: len({}.keys() | m()), "isub": lambda m: collections.Counter(m()), "writelines": lambda m: __import__("io").StringIO().writelines(m()),
}
for k, m in mk.items():
    print("==", k)
    for n, f in use.items(): t(n, lambda: f(m))
    print()
class E:
    "a source that fails, then goes on"
    def __init__(self, exc): self.n = 0; self.exc = exc
    def __iter__(self): return self
    def __next__(self):
        self.n += 1
        if self.n in (2, 5): raise self.exc(self.n)
        if self.n > 9: raise StopIteration
        return self.n
for exc in StopIteration, ValueError:
    for name, f in {
      "map": lambda s: map(str, s), "filter": lambda s: filter(None, s), "zip": lambda s: zip(s, s), "strict": lambda s: zip(s, s, strict=True), "enumerate": enumerate, "accumulate": I.accumulate, "batched": lambda s: I.batched(s, 3), "chain": lambda s: I.chain(s, "ab"),
      "chain2": lambda s: I.chain.from_iterable(map(str, s)), "compress": lambda s: I.compress(s, I.repeat(1)), "compress2": lambda s: I.compress(I.count(), s), "cycle": I.cycle, "dropwhile": lambda s: I.dropwhile(lambda x: x < 4, s), "takewhile": lambda s: I.takewhile(lambda x: x, s), "filterfalse": lambda s: I.filterfalse(lambda x: 0, s), "groupby": lambda s: map(lambda p: p[0], I.groupby(s)), "groups": lambda s: next(I.groupby(s, lambda x: 0))[1],
      "islice": lambda s: I.islice(s, 0, 20, 2), "pairwise": I.pairwise, "starmap": lambda s: I.starmap(int, map(lambda x: (x,), s)), "tee": lambda s: I.tee(s)[1], "longest": lambda s: I.zip_longest(s, "ab"),
      "self": lambda s: s}.items():
        out = []
        it = f(E(exc))
        for _ in range(8):
            try: out.append(next(it))
            except Exception as e: out.append(type(e).__name__[0] + str(getattr(e, "value", e)))
        print(exc.__name__, name, *out)
for exc in StopIteration, ValueError:
    def bad(*a):
        if a[-1] == 2: raise exc("f")
        return a[-1]
    for name, f in {"map": lambda: map(bad, range(5)), "filter": lambda: filter(bad, range(5)), "accumulate": lambda: I.accumulate(range(5), bad), "starmap": lambda: I.starmap(bad, zip(range(5))), "takewhile": lambda: I.takewhile(bad, range(1, 5)), "dropwhile": lambda: I.dropwhile(bad, range(1, 5)),
       "filterfalse": lambda: I.filterfalse(bad, range(5)), "groupby": lambda: map(lambda p: p[0], I.groupby(range(5), bad)), "groups": lambda: next(I.groupby(range(1, 5), bad))[1], "iter": lambda: iter(I.count().__next__, 3)}.items():
        out = []
        it = f()
        for _ in range(7):
            try: out.append(next(it))
            except Exception as e: out.append(type(e).__name__[0] + str(getattr(e, "value", e)))
        print(exc.__name__, name, *out)
def co():
    async def c(): return 7
    return c().__await__()
i = co()
try: next(i)
except StopIteration as e: print("await", e.value)
print(list(co()), next(co(), 9), (lambda g: [*g])(x for x in co()))
