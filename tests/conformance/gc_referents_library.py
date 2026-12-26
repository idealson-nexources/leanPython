"""What `gc.get_referents` shows of iterators, aliases, patterns and other objects of the library"""
import gc, itertools, functools, io, collections, types, operator, weakref, re
# what is still shown otherwise: docs/next-language.md, 3.7
unlike = {"lru", "cmpkey", "ckey", "mc", "sio", "bio", "mv", "tee", "deqiter", "tee2", "inst", "gen", "func"}
class A: pass
a = A(); a.x = 1; a.__dict__
def g(z=[1]): yield z
def names(o):
    r = []
    for x in gc.get_referents(o):
        r.append(type(x).__name__ if not isinstance(x, (int, str, list)) else repr(x))
    return r
L=[1,2]
T = {
 "inst": a, "gen": g(), "func": g, "meth": a.__init__, "bound": types.MethodType(g, a),
 "chain": itertools.chain([1], [2]), "count": itertools.count(5), "cycle": itertools.cycle([1]), "islice": itertools.islice([1], 1),
 "zip": zip([1],[2]), "map": map(str,[1]), "filter": filter(None,[1]), "enum": enumerate([1]), "rev": reversed([1]),
 "listiter": iter(L), "dictiter": iter({1:2}), "setiter": iter({1}), "tupiter": iter((1,)), "striter": iter("ab"), "rangeit": iter(range(3)),
 "lru": functools.lru_cache(g), "partial": functools.partial(g, 1, k=2), "cmpkey": functools.cmp_to_key(g)(1), "ckey": functools.cmp_to_key(g),
 "deque": collections.deque([1]), "od": collections.OrderedDict(a=[1]), "dd": collections.defaultdict(list, a=[1]),
 "prop": property(g, g), "sm": staticmethod(g), "cm": classmethod(g), "itemg": operator.itemgetter([1]), "attrg": operator.attrgetter("a"), "mc": operator.methodcaller("a", 1),
 "ref": weakref.ref(a), "ref2": weakref.ref(a, g), "proxy": weakref.proxy(a), "sio": io.StringIO(), "bio": io.BytesIO(), "ns": types.SimpleNamespace(a=[1]),
 "mp": types.MappingProxyType({1:2}), "slice": slice([1],[2]), "cell": (lambda: a).__closure__ , "mv": memoryview(b"a"), "exc": ValueError([1]), "super": super(A, a),
 "accum": itertools.accumulate([1], g), "tee": itertools.tee([1])[0], "groupby": itertools.groupby([1]), "product": itertools.product([1],[2]), "perm": itertools.permutations([1,2]), "comb": itertools.combinations([1,2],1),
 "starmap": itertools.starmap(g,[1]), "takew": itertools.takewhile(g,[1]), "repeat": itertools.repeat([1]), "zl": itertools.zip_longest([1]), "pairw": itertools.pairwise([1]), "compress": itertools.compress([1],[1]), "ff": itertools.filterfalse(g,[1]), "drop": itertools.dropwhile(g,[1]), "batched": itertools.batched([1],1),
 "ga": list[int], "union": int|str, "keys": {1:[2]}.keys(), "set": {1}, "fs": frozenset([1]), "tb": None, "deqiter": iter(collections.deque([1])), "mod": types.ModuleType("m"), "code": g.__code__, "re": re.compile("a"), "match": re.match("a","a"), "getset": A.__dict__["__dict__"], "wrapper": int.__dict__["__add__"], "mw": (1).__add__, "builtin": len, "bm": [].append, "cls": A,
}
for k, o in T.items():
    if k in unlike: continue
    try: print(k, names(o))
    except Exception as e: print(k, repr(e))
def adv(i, n=2):
    for _ in range(n): next(i, None)
    return i
import re
T2 = {"zl2": adv(itertools.zip_longest([1,2,3],[1],fillvalue=[9])), "acc2": adv(itertools.accumulate([1,2,3], initial=[7]),1), "acc3": adv(itertools.accumulate([1,2,3])), "gb2": adv(itertools.groupby([1,1,2])),
 "cyc2": adv(itertools.cycle([1]),3), "isl2": adv(itertools.islice([1],5),3), "pw2": adv(itertools.pairwise([1,2,3,4]),1), "ch2": adv(itertools.chain([1,2],[3])), "ch3": adv(itertools.chain([1,2],[3]),5), "tee2": adv(itertools.tee([1,2,3])[0],1), "cnt2": itertools.count(1.5,2), "cnt3": itertools.count(2**70), "cnt4": itertools.count(1,2), "rep": itertools.repeat(5,3), "ig": operator.itemgetter(1,2), "ag": operator.attrgetter("a.b"), "ag2": operator.attrgetter("a","b.c"), "re2": re.compile("(?P<x>a)(b)"), "ga2": dict[str, list[int]], "si2": adv(iter("abc")), "si3": adv(iter("abc"),5), "ns0": types.SimpleNamespace(),
 "tw": adv(itertools.takewhile(g,[1])), "grp": next(itertools.groupby([1]))[1], "mem": A.__dict__["__weakref__"], "meth": str.join, "prod2": adv(itertools.product([1,2],"ab"))}
for k, o in T2.items():
    if k in unlike: continue
    try: print(k, names(o))
    except Exception as e: print(k, repr(e))
