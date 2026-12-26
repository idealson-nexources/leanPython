# for each method and operator of the immutable types, and the functions of some modules: is the result (or an item of it) one of the arguments?
import operator, builtins, itertools, functools, collections, heapq, copy, math, statistics, random, bisect, struct, types, sys, re, string, textwrap, os.path, json, fractions, decimal
V = {"S": "".join(["mis", "sing"]), "E": "".join(["", ""]), "F": float("1.5"), "N": float("nan"), "I": int("12345"), "B": int("9" * 30), "C": complex("1+2j"), "Y": bytes([65, 66, 67]), "T": tuple([1000, 2000]), "R": range(int("7")), "0": 0, "1": 1, "e": (), "f": 0.0, "g": 1.0, "s": " ", "b": b""}
def tell(n, r, a):
    out = [k for k, v in a if r is v]
    if not out and type(r) in (list, tuple): out = ["%d:%s" % (i, k) for i, x in enumerate(r[:3]) for k, v in a if x is v and not (type(v) is int and v < 257)]
    if out: print(n, *out)
big = {"S", "F", "N", "I", "B", "C", "Y", "T", "R"}
def go(n, f, lens=(1, 2)):
    for k in lens:
        for c in itertools.product(V, repeat=k):
            if not big & set(c): continue
            a = [(x, V[x]) for x in c]
            try: r = f(*[v for _, v in a])
            except (Exception, SystemExit): continue
            tell(n + "(" + ",".join(c) + ")", r, [x for x in a if x[0] in big])
for t in (str, float, int, complex, bytes, tuple, range):
    for n in sorted(dir(t)):
        if n in ("__class__", "__getattribute__", "__init_subclass__", "__subclasshook__", "__dir__", "__reduce_ex__", "__reduce__"): continue
        x = getattr(t, n)
        if type(x).__name__ in ("getset_descriptor", "member_descriptor"): x = x.__get__; go(t.__name__ + "." + n, x, (1,)); continue
        if callable(x) and not (n in ("to_bytes", "__round__", "__mul__", "__rmul__", "__pow__", "__lshift__", "__rpow__", "__rlshift__")): go(t.__name__ + "." + n, x, (1, 2, 3) if n in ("replace", "translate", "__getitem__") else (1, 2))
for n in sorted(dir(operator)):
    if n[0] != "_" and n not in ("lshift", "pow", "ilshift", "ipow", "mul", "imul"): go("operator." + n, getattr(operator, n))
for n in ("abs", "bytes", "complex", "divmod", "float", "format", "int", "max", "min", "next", "range", "repr", "round", "slice", "sorted", "str", "sum", "tuple", "list", "ascii", "iter", "reversed", "object", "getattr", "hash", "type"): go(n, getattr(builtins, n))
for m, ns in ((math, None), (copy, ("copy", "deepcopy")), (sys, ("intern",)), (os.path, ("normpath", "basename", "dirname", "join", "split", "splitext", "abspath", "expanduser", "normcase", "expandvars")), (heapq, ("nlargest", "nsmallest")), (functools, ("reduce",)), (re, ("escape",)), (statistics, ("mean", "median")), (textwrap, ("dedent", "indent"))):
    for n in ns or dir(m):
        f = getattr(m, n)
        if n[0] != "_" and callable(f) and n not in ("factorial", "comb", "perm", "ldexp"): go(m.__name__.split(".")[-1] + "." + n, f)
for f in ("%s", "%.3s", "%d", "%10s", "%s%s", "{}", "{:}", "{!s}", "{:s}", "{:3}", "{0}"):
    for k in "SFIY":
        try: r = f % V[k] if "%" in f else f.format(V[k])
        except (TypeError, ValueError): continue
        tell(f"{f!r} {k}", r, [(k, V[k])])
