# Keys of a class derived from str with an __eq__ of its own: dicts, and names of arguments given by **.
class B(str):
    def __eq__(s, o): return False
    def __hash__(s): return str.__hash__(s)
k = "k"
d = {B("k"): 1, "k": 2}; print("display", len(d))
d = {B("k"): 1}; d["k"] = 2; print("item", len(d))
d = {B("k"): 1}; d[k] = 2; print("item var", len(d))
d = {}; d[B("k")] = 1; d["k"] = 2; print("both items", len(d))
d = {"k": 2}; d[B("k")] = 1; print("reverse", len(d))
d = {B("k"): 1}; print("get", d.get("k"), "k" in d, k in d)
try: print(d["k"])
except KeyError as e: print("KeyError", e)
d = dict([(B("k"), 1), ("k", 2)]); print("dict()", len(d))
d = {B("k"): 1}; d.update(k=2); print("update kw", len(d))
d = {B("k"): 1}; d.update({"k": 2}); print("update", len(d))
d = {B("k"): 1} | {"k": 2}; print("or", len(d))
d = {B("k"): 1}; d.setdefault("k", 2); print("setdefault", len(d))
d = {B("k"): 1}; print("pop", d.pop("k", None), len(d))
print("set", len({B("k"), "k"}), len({"k", B("k")}), "k" in {B("k")})
print({x: 0 for x in (B("k"), "k")}.__len__(), len({**{B("k"): 1}, "k": 2}), len({B("k"): 1, **{"k": 2}}))
print({B("k"): 1} == {"k": 1}, {"k": 1} == {B("k"): 1})
print("k" == B("k"), B("k") == "k", ["k"] == [B("k")], [B("k")].count("k"), ("k",).index("k"), "k" in [B("k")], B("k") in ["k"])

class T(str):
    def __eq__(s, o): return True
    def __hash__(s): return str.__hash__(s)
class E(str):
    def __eq__(s, o): raise ValueError("eq")
    def __hash__(s): return str.__hash__(s)
def t(f):
    try: print(f())
    except Exception as e: print(type(e).__name__, e)
d = {B("k"): 1, "k": 2}
print(len(d), [type(x).__name__ for x in d])
def f(*, k=0): return k
def g(**k): return [(type(x).__name__, v) for x, v in k.items()]
def h(a, b=2, *, k=0, **kw): return a, b, k, kw
class C:
    def __init__(self, k=0): self.k = k
    def m(self, k=0): return k
for K in B, T, E:
    print(K.__name__)
    t(lambda: f(**{K("k"): 1}))
    t(lambda: g(**{K("k"): 1, "k": 2}))
    t(lambda: g(**{"k": 1, K("k"): 2}))
    t(lambda: g(**{K("k"): 1}, k=2))
    t(lambda: g(**{K("k"): 1}, **{K("k"): 3}))
    t(lambda: h(1, **{K("b"): 5}))
    t(lambda: h(1, **{K("z"): 5}))
    t(lambda: h(1, k=3, **{K("k"): 5}))
    t(lambda: C(**{K("k"): 5}).k)
    t(lambda: C().m(**{K("k"): 5}))
    t(lambda: f(**{K("nope"): 5}))
