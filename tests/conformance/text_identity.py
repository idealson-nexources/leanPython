# Which object a text is, for the texts that methods, dicts and operators give back.
import pickle, copy, sys
def same(name, a, b): print(name, a is b, id(a) == id(b))
P = chr(0x10F800); S = "\ud800"
for name, s in ("ascii", "abc def" * 3), ("accents", "été " * 3), ("reserved", "a" + P + "b" * 3), ("surrogate", "a" + S + "b" * 3):
    s = "".join([s, "!"])
    print("--", name, len(s), ascii(s[:4]))
    same("str", str(s), s); same("slice", s[:], s); same("+ ''", s + "", s); same("'' +", "" + s, s); same("* 1", s * 1, s); same("1 *", 1 * s, s)
    same("strip", s.strip("x"), s); same("replace", s.replace("zz", "y"), s); same("replace same", s.replace("b", "b"), s)
    same("ljust", s.ljust(2), s); same("zfill", s.zfill(2), s); same("removeprefix", s.removeprefix("z"), s); same("removesuffix", s.removesuffix("z"), s)
    same("join", "-".join([s]), s); same("format", format(s), s); same("format ''", format(s, ""), s); same("f", f"{s}", s); same("%", "%s" % s, s)
    same("split", s.split("zz")[0], s); same("rsplit", s.rsplit("zz")[0], s); same("partition", s.partition("zz")[0], s); same("splitlines", s.splitlines()[0], s)
    same("copy", copy.copy(s), s); same("deepcopy", copy.deepcopy(s), s)
    d = {s: 1}; other = "".join(list(s)); d[other] = 2
    same("dict key", next(iter(d)), s); same("other", other, s); print(other == s, hash(other) == hash(s), d)
    e = dict(d); same("dict copy", next(iter(e)), s); same("set", next(iter({s, other})), s)
    a, b = pickle.loads(pickle.dumps([s, s])); same("pickle", a, b); print(a == s)
    t = (s, s); same("tuple", t[0], t[1]); l = [other, s]; print(l.index(s), l.count(s))
    same("intern", sys.intern(other), sys.intern(s))
    match s:
        case str() as m: same("match", m, s)
for c in "a", "é", "€", P, S: x = c + "z"; print(ascii(c), x[0] is x[0], [ascii(y) for y in x], ascii(next(iter(x))), x[0] == c)
