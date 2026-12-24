# Values nested without end, in a thread, whose stack is short: a result or RecursionError, never the end of the process.
import ast, copy, gc, itertools, marshal, pickle, pprint, sys, threading, types

N = 30000

def nest(f, x, n=N):
    for _ in range(n): x = f(x)
    return x

def run(name, make, use):
    def work():
        try: use(make())
        except (RecursionError, MemoryError, ValueError): pass
        print(name, "ends", flush=True)
    t = threading.Thread(target=work); t.start(); t.join()

sets = lambda: nest(lambda x: frozenset((x,)), 1)
for name, use in dict(
        repr=repr, str=str, format=lambda x: f"{x!r:>5}", eq=lambda x: x == sets(), ne=lambda x: x != sets(), member=lambda x: x in [sets()],
        index=lambda x: [sets()].index(x), subset=lambda x: x.issubset(sets()), union=lambda x: x | sets(), key=lambda x: {x: 1}[sets()], pprint=pprint.pformat).items():
    run("frozenset " + name, sets, use)

methods = lambda: nest(lambda x: types.MethodType(x, 1), len)
for name, use in dict(eq=lambda x: x == methods(), ne=lambda x: x != methods(), hash=hash, member=lambda x: x in [methods()], key=lambda x: {x: 1}[methods()], repr=repr).items():
    run("method " + name, methods, use)
run("method self", lambda: nest(lambda x: types.MethodType(len, x), 1), hash)

for name, f in dict(
        map=lambda x: map(tuple, x), filter=lambda x: filter(None, x), zip=lambda x: zip(x), enumerate=enumerate, chain=itertools.chain, islice=lambda x: itertools.islice(x, 5),
        from_iterable=lambda x: itertools.chain.from_iterable(iter([x])), cycle=itertools.cycle, compress=lambda x: itertools.compress(x, [1, 1]),
        dropwhile=lambda x: itertools.dropwhile(lambda y: False, x), takewhile=lambda x: itertools.takewhile(lambda y: True, x),
        filterfalse=lambda x: itertools.filterfalse(lambda y: False, x), starmap=lambda x: itertools.starmap(lambda *a: a, x),
        accumulate=itertools.accumulate, pairwise=itertools.pairwise, batched=lambda x: itertools.batched(x, 2), zip_longest=itertools.zip_longest,
        tee=lambda x: itertools.tee(x)[0], groupby=itertools.groupby).items():
    run(name + " next", lambda: nest(f, iter([(1,), (2,), (3,)])), lambda x: next(x, None))

proxies = lambda: nest(types.MappingProxyType, {1: 2})
for name, use in dict(repr=repr, get=lambda x: x.get(1), item=lambda x: x[1], len=len, iter=list, member=lambda x: 1 in x, eq=lambda x: x == {1: 2}, id=id,
                      pprint=pprint.pformat).items():
    run("proxy " + name, proxies, use)

for f in staticmethod, classmethod, property:
    run(f.__name__ + " abstract", lambda: nest(f, len, 15000), lambda x: x.__isabstractmethod__)

tuples = lambda: nest(lambda x: (x,), 1)
for name, use in dict(tracked=gc.is_tracked, marshal=marshal.dumps, repr=repr, hash=hash, eq=lambda x: x == tuples(), copy=copy.deepcopy, pickle=pickle.dumps).items():
    run("tuple " + name, tuples, use)
for n in 1999, 2000, 5000, N:
    for f in (lambda x: (x,)), (lambda x: [x]):
        try: print(n, len(marshal.dumps(nest(f, 1, n))))
        except ValueError as e: print(n, e)
code = compile("1", "f", "eval")
codes = lambda n=N: nest(lambda x: code.replace(co_consts=(x,)), 1, n)
run("code marshal", codes, marshal.dumps)
for n in 100, 5000:
    try:
        x = marshal.loads(marshal.dumps(codes(n)))
        for _ in range(n): x = x.co_consts[0]
        print(n, x)
    except ValueError as e: print(n, e)
run("pickle loads", lambda: b"\x80\x04)" + b"\x85" * 300000 + b".", pickle.loads)
run("slice", lambda: nest(lambda x: slice(x), 1), repr)
run("slice eq", lambda: nest(lambda x: slice(x), 1), lambda x: x == nest(lambda x: slice(x), 1))

for name, src in dict(add="+".join(["x"] * 100000), attribute="x" + ".a" * 100000, call="x" + "()" * 100000).items():
    run("ast " + name, lambda: src, ast.parse)
    run("compile " + name, lambda: src, lambda s: compile(s, "f", "eval"))

# generators and coroutines that wait for each other, with little left of the stack
def gen(g):
    yield from g
class Wait:
    def __await__(self): yield 1
async def coro(c): return await c
sys.setrecursionlimit(100000)
def deep(n, act):
    try:
        if n < 30000: return deep(n + 1, act)
    except RecursionError:
        if n % 200: raise
    return act()
for name, make in dict(gen=lambda: nest(gen, iter([1, 2]), 8000), genexp=lambda: nest(lambda x: (i for i in x), iter([1, 2]), 8000), coro=lambda: nest(coro, Wait(), 8000)).items():
    run(name, lambda: 0, lambda _: deep(0, lambda: make().send(None)))
