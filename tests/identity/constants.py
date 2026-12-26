import sys
def show(n, *r): print(n, *["T" if x else "." for x in r])
def f(): return "abc", "a b", 1000, 1.5, 10 ** 20, (1, 2), b"xyz", 2j, "é", "x" * 5
def g(): return "abc", "a b", 1000, 1.5, 10 ** 20, (1, 2), b"xyz", 2j, "é", "x" * 5
show("two functions", *[a is b for a, b in zip(f(), g())]); show("same function twice", *[a is b for a, b in zip(f(), f())])
ns = {}; exec('def h(): return "abc", "a b", 1000, 1.5, 10 ** 20, (1, 2), b"xyz", 2j, "é", "x" * 5', ns); show("another module", *[a is b for a, b in zip(f(), ns["h"]())])
j = "".join
show("dynamic", j(["ab", "c"]) is "abc", sys.intern(j(["ab", "c"])) is "abc", sys.intern(j(["a", " b"])) is "a b", sys.intern(j(["q w"])) is sys.intern(j(["q ", "w"])))
class K:
    attr = 1
    def meth(self, par): loc = 1
o = K(); o.inst = 1
show("names", K.__name__ is "K", list(vars(o))[0] is "inst", "attr" in [x for x in vars(K) if x is "attr"], K.meth.__name__ is "meth", K.meth.__code__.co_varnames[1] is "par", f.__name__ is "f", dir(o)[-1] is "meth", K.__module__ is __name__, type(1).__name__ is "int", sys.__name__ is "sys", [k for k in globals() if k == "show"][0] is "show")
setattr(o, j(["dy", "n"]), 1); show("setattr", list(vars(o))[-1] is "dyn"); o.__dict__[j(["dy", "m"])] = 1; show("dict of object", list(vars(o))[-1] is "dym")
def kw(**k): return list(k)[0]
show("keywords", kw(abc=1) is "abc", kw(**{j(["ab", "c"]): 1}) is "abc", kw(**{j(["p q"]): 1}) is "p q")
x = 1000; y = 1000; show("module line", x is y, x is 1000, 1.5 is 1.5, "a b" is "a b", (1, 2) is (1, 2), -1000 is -1000, x + 1 is x + 1)
s = "a,bb,a"; p = s.split(","); show("split", p[0] is p[2], p[0] is "a", p[1] is "bb")
import json; d = json.loads('[{"key": "val", "key2": 1}, {"key": "val", "key2": 1}]'); show("json", *[a is b for a, b in zip(d[0], d[1])], d[0]["key"] is d[1]["key"], list(d[0])[0] is "key")
import pickle; class_ = pickle.loads(pickle.dumps({"attr1 x": "v v"})); show("pickle", *[a is b for a, b in zip(class_, pickle.loads(pickle.dumps({"attr1 x": "v v"})))])
o2 = pickle.loads(pickle.dumps(o)); show("pickle attributes", *[a is b for a, b in zip(vars(o), vars(o2))])
import collections; N = collections.namedtuple("N", "aa bb"); show("namedtuple", N._fields[0] is "aa")
i = 0; ids = set(); keep = []
for k in range(1000, 1010): keep.append(k); ids.add(id(k))
show("range items", len(ids) == 10)
v = 1000.5; q = v; v += 1; show("augmented", q == 1000.5, q is not v); v = 5000; q = v; v += 0; show("plus 0", q is v)
s = j(["aa", "bb"]); q = s; s += "c"; show("str +=", q == "aabb", s is not q); i1 = id(s); s += ""; show("str += empty", id(s) == i1)
l = [1000, 1000]; show("list const", l[0] is l[1]); l = [int("1000")] * 3; show("list times", l[0] is l[2]); l.sort(); show("sorted", l[0] is l[2])
show("attribute of code", f.__code__.co_consts[1] is f()[0] if len(f.__code__.co_consts) > 2 else None, f.__code__.co_name is "f", f.__code__.co_filename is g.__code__.co_filename)
