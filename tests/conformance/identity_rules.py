# which rules of identity CPython follows for immutable values: one line each
import sys, copy, pickle, weakref, collections, json, operator, functools, itertools
def w(x): return x
def j(*a): return "".join(a)
F = lambda: float("1.5"); I = lambda: int("12345"); B = lambda: int("9" * 30); S = lambda: j("mis", "sing"); C = lambda: complex("1+2j")
R = lambda: range(int("3")); L = lambda: slice(int("1"), 2); Y = lambda: bytes([1, 2, 3]); T = lambda: tuple([1, 2])
mk = dict(F=F, I=I, B=B, S=S, C=C, R=R, L=L, Y=Y, T=T)
def show(n, *r): print(n, *["T" if x else "." for x in r])
for n, f in mk.items():
    a = f(); b = f()
    show(n + " made twice", a is b); show(n + " itself", a is a, a is w(a), w(a) is a)
    class K: pass
    o = K(); o.x = a; l = [a]; d = {1: a}; t = (a,); s = K; s.y = a
    show(n + " kept", o.x is a, l[0] is a, d[1] is a, t[0] is a, s.y is a, getattr(o, "x") is a, vars(o)["x"] is a, l.pop() is a)
    def g(x, *r, k=None, **kw): return [x, r[0], k, kw["z"]]
    show(n + " passed", *[x is a for x in g(a, a, k=a, z=a)], *[x is a for x in functools.partial(g, a, a, k=a)(z=a)])
    def gen():
        x = yield a
        yield x
        return a
    q = gen(); show(n + " generator", next(q) is a, q.send(a) is a)
    def cl():
        nonlocal_ = a
        def h(): return nonlocal_
        return h
    show(n + " closure", cl()() is a)
    show(n + " iterated", *[x is a for x in [a]], *[x is a for x in (a,)], *[x is a for x in {1: a}.values()], *[x is a for x in map(w, [a])], *[x is a for _, x in enumerate([a])], *[x[0] is a for x in zip([a])], *[x is a for x in itertools.chain([a])], *[x is a for x in sorted([a])], *[x is a for x in list(reversed([a]))], *[x is a for x in list([a])], *[x is a for x in filter(lambda z: True, [a])])
    if n != "L": show(n + " key", next(iter({a: 1})) is a, list({a: 1}.items())[0][0] is a, next(iter({a})) is a, {a: 1}.popitem()[0] is a, {a}.pop() is a, next(iter(frozenset([a]))) is a, list(dict.fromkeys([a]))[0] is a)
    show(n + " copy", copy.copy(a) is a, copy.deepcopy(a) is a, copy.deepcopy([a, a])[0] is a)
    p = pickle.loads(pickle.dumps([a, a])); show(n + " pickle", p[0] is a, p[0] is p[1])
    show(n + " id", id(a) == id(a), id(a) == id(b), id(a) == id(w(a)), id(l and l[0] or a) == id(a), len({id(x): x for x in [a, b]}) == 2)
    show(n + " or/if", (a or 0) is a, (0 or a) is a, (a and a) is a, (a if a else 0) is a, (z := a) is a, max(a, a, key=lambda x: 0) is a)
    show(n + " deque", collections.deque([a])[0] is a, collections.OrderedDict({1: a})[1] is a, collections.defaultdict(None, {1: a})[1] is a, list(collections.ChainMap({1: a}).values())[0] is a, [*[a]][0] is a, (*[a],)[0] is a, {**{1: a}}[1] is a)
    x, (y, *z) = a, [a, a]; show(n + " unpack", x is a, y is a, z[0] is a)
    show(n + " match", next(iter([m for m in [a] if m is a])) is a)
    try: raise ValueError(a)
    except ValueError as e: show(n + " exception", e.args[0] is a)
    try: weakref.ref(a); r = "yes"
    except TypeError as e: r = str(e)
    print(n + " weakref", r)
    ca = sys.getrefcount(a); k = [a, a, a]; print(n + " refcount +3:", sys.getrefcount(a) - ca, ca < 1000)
a = S(); b = F(); c = I(); y = Y(); t = T()
show("own type", str(a) is a, float(b) is b, int(c) is c, bytes(y) is y, tuple(t) is t, "%s" % a is a, f"{a}" is a, format(a) is a, "{}".format(a) is a)
show("str same", a[:] is a, a + "" is a, "" + a is a, a.strip() is a, a.replace("z", "") is a, a * 1 is a, a.lower() is a, a.ljust(2) is a, a.expandtabs() is a, a.translate({}) is a, a.removeprefix("q") is a, "".join([a]) is a, a.split(",")[0] is a, a.partition(",")[0] is a, a.center(1) is a, a.zfill(1) is a, a.format() is a, a % () is a, a.__str__() is a, a.lstrip() is a, a[0:100] is a, a.splitlines()[0] is a, a.rsplit()[0] is a, a.casefold() is a, a.encode().decode() is a)
show("bytes same", y[:] is y, y + b"" is y, b"" + y is y, y.strip() is y, y * 1 is y, y.replace(b"z", b"") is y, b"".join([y]) is y, y.split(b",")[0] is y, y.ljust(1) is y)
show("tuple same", t[:] is t, t + () is t, () + t is t, t * 1 is t)
show("num same", +c is c, c + 0 is c, 0 + c is c, c * 1 is c, abs(c) is c, int(c) is c, c.__int__() is c, c.real is c, c.numerator is c, round(c) is c, c.conjugate() is c, c | 0 is c, c // 1 is c, c >> 0 is c, c << 0 is c, operator.index(c) is c, c.__index__() is c, -(-c) is c)
show("float same", +b is b, b + 0 is b, abs(b) is b, b.real is b, b.conjugate() is b, float.__float__(b) is b, b * 1 is b)
show("small ints", *[int(str(i)) is int(str(i)) for i in (-6, -5, 0, 256, 257)], 128 + 128 is 256 + 0, len("a" * 300) is len("b" * 300), len("a" * 200) is len("b" * 200))
show("chars", chr(97) is "xa"[1], chr(255) is chr(255), chr(256) is chr(256), "abc"[1] is "xbx"[1], j() is "", bytes([65]) is b"xA"[1:], a[0:1] is "m", "é"[0] is "aé"[1], "ā"[0] is "aā"[1], b"" is bytes())
