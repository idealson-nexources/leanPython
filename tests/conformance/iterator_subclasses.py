import itertools as I, collections, io, csv, re
def mk(base, *args):
    class S(base):
        def __next__(s):
            log.append("n"); return super().__next__()
    S.__name__ = base.__name__
    return lambda: S(*args)
bases = [mk(map, str, "ab"), mk(filter, None, "ab"), mk(zip, "ab", "cd"), mk(enumerate, "ab"), mk(reversed, "ab"), mk(I.groupby, "aab"), mk(I.chain, "ab"), mk(I.islice, "ab", 2), mk(I.count, 1), mk(I.cycle, "ab"), mk(I.repeat, 1, 2),
  mk(I.accumulate, [1, 2]), mk(I.takewhile, bool, [1, 1]), mk(I.dropwhile, bool, [0, 1]), mk(I.filterfalse, bool, [0, 0]), mk(I.product, "ab"), mk(I.permutations, "ab"), mk(I.combinations, "ab", 1), mk(I.compress, "ab", [1, 1]), mk(I.starmap, max, [(1, 2)] * 2), mk(I.pairwise, "abc"), mk(I.batched, "ab", 1), mk(I.zip_longest, "ab", "c"), mk(io.StringIO, "a\nb"), mk(io.BytesIO, b"a\nb"), mk(I.combinations_with_replacement, "ab", 1)]
def two(it):
    out = []
    for x in it:
        out.append(x)
        if len(out) == 2: break
    return len(out)
def nex(it): return len([next(it), next(it)])
def brk(it):
    for x in it: return 1
    return 0
def exh(it):
    n = 0
    for x in it:
        n += 1
        if n == 3: break
    return n
def gen(it): yield from it
uses = {"for": two, "next": nex, "first": brk, "exh": exh, "in": lambda it: object() in I.islice(it, 3), "list": lambda it: len(list(I.islice(it, 3))), "zip": lambda it: len(list(zip(range(3), it))), "map": lambda it: len(list(map(lambda x, y: 1, range(2), it))), "comp": lambda it: len([1 for x, y in zip(it, range(2))]),
  "unpack": lambda it: [a for a, *_ in [I.islice(it, 2)]] and 1, "any": lambda it: any(x is None for x in I.islice(it, 3)), "gen": lambda it: len(list(I.islice(gen(it), 3))), "chain": lambda it: len(list(I.islice(I.chain(it), 3))), "from": lambda it: len(list(I.islice(I.chain.from_iterable([it]), 3))), "enum": lambda it: len(list(I.islice(enumerate(it), 3))),
  "dunder": lambda it: len([it.__next__(), it.__next__()]), "default": lambda it: [next(it, 0) for _ in range(3)] and 3, "group": lambda it: len(list(I.islice(I.groupby(it), 3))), "tee": lambda it: len(list(I.islice(I.tee(it)[0], 3)))}
full = {"tuple": tuple, "set": set, "sorted": lambda i: sorted(i, key=str), "deque": collections.deque, "join": lambda i: ",".join(map(str, i)), "star": lambda i: [*i], "call": lambda i: (lambda *a: a)(*i), "contains": lambda i: object() in i, "extend": lambda i: [].extend(i), "max": lambda i: max(i, key=str), "dict": lambda i: dict.fromkeys(i), "Counter": collections.Counter, "all": lambda i: all([True for _ in i]), "unp": lambda i: exec("a, *b = i", {"i": i}), "sum": lambda i: sum(1 for _ in i), "all2": all, "cnt": lambda i: __import__("operator").countOf(i, object())}
for m in bases:
    for group in uses, full:
        for u, f in group.items():
            if u == "join": continue
            it = m()
            if group is full and type(it).__name__ in ("count", "cycle"): continue
            log = []
            try: r = f(it)
            except Exception as e: r = type(e).__name__
            print(type(it).__name__, u, len(log), r if isinstance(r, (int, str)) else "")
import itertools as I, copy, pickle, warnings
warnings.simplefilter("ignore")
class M(map): pass
class E(enumerate):
    def __iter__(s): return iter([9])
class Z(zip):
    def __init__(s, *a): s.a = a
    def __next__(s):
        try: return super().__next__() + (1,)
        except StopIteration: raise StopIteration("end")
class G(I.groupby): pass
class C(I.count):
    def __next__(s): raise ValueError("no")
m = M(str, "ab"); m.y = 2; print(iter(m) is m, m.__iter__() is m, map.__iter__(m) is m, iter(m).y, list(m), next(m, 0))
print(list(E("ab")), list(Z("ab", "cd")), [k for k, _ in G("aab")])
z = Z("a", "b"); next(z)
try: next(z)
except StopIteration as e: print(e.value)
def f(it): return (yield from it)
g = f(Z("a", "b")); print(next(g))
try: next(g)
except StopIteration as e: print(e.value)
for u in list, tuple, lambda c: next(iter(c)), lambda c: [*c], lambda c: 1 in c:
    try: u(C())
    except ValueError as e: print(e)
for t in map, zip, enumerate, I.chain, I.count:
    print(t.__iter__.__doc__, t.__iter__.__text_signature__, t.__iter__.__name__, type(t.__iter__).__name__)
    for a in (), (1,), (t.__new__(t, *((str, "a") if t is map else ("a",) if t is enumerate else ())), 1):
        try: print(t.__iter__(*a))
        except TypeError as e: print(e)
    x = t.__new__(t, *((str, "a") if t is map else ("a",) if t is enumerate else ()))
    for a in (1,), :
        try: x.__iter__(*a)
        except TypeError as e: print(e)
    try: x.__iter__(a=1)
    except TypeError as e: print(e)
c = copy.copy(M(str, "xyz")); print(type(c).__name__, list(c))
