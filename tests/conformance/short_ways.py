# json.dumps, weak references, attrgetter, the MRO of a class with one base.
import json, weakref, gc, operator
from weakref import ref, proxy, WeakKeyDictionary, WeakSet


def show(f, *a, **k):
    try:
        print(repr(f(*a, **k)))
    except Exception as e:
        print(type(e).__name__, e)


# --- json
nan = float("nan")
show(json.dumps, [1, -2, 10 ** 30, 1.5, -0.0, 1e100, True, False, None, "é\n\"\\\x01\U0001f600", (), [], {}, (1, (2,)), {"a": {}}])
show(json.dumps, {1: 1, 1.5: 2, True: 3, None: 4, "x": 5, 10 ** 20: 6})
show(json.dumps, {(1, 2): 1, "a": 2, b"x": 3}, skipkeys=True)
show(json.dumps, {(1, 2): 1})
show(json.dumps, {"b": 1, "a": [1, {"d": 1, "c": 2}]}, sort_keys=True)
show(json.dumps, {"b": 1, 2: 1}, sort_keys=True)
show(json.dumps, {"a": 1, "b": [1, 2]}, separators=(",", ":"))
show(json.dumps, "é", ensure_ascii=False)
show(json.dumps, [nan, -float("inf")])
show(json.dumps, [nan], allow_nan=False)
show(json.dumps, {nan: 1}, allow_nan=False)
show(json.dumps, object)
show(json.dumps, {"a": {1, 2}}, default=sorted)
show(json.dumps, {"a": [1, {2: [3, "é"]}], "b": ()}, indent=2)
l = [1]
l.append(l)
show(json.dumps, l)
d = {}
d["d"] = [d]
show(json.dumps, d)
show(json.dumps, 1j, default=lambda o: o)
show(json.dumps, [[]], check_circular=False)


class L(list):
    def __iter__(self):
        return iter([7, 8])


class D(dict):
    def items(self):
        return [("k", 1), (2, "v")]


show(json.dumps, [L([1]), D(a=1), L(), D()])


# what `default` changes meanwhile
def grow(o):
    if len(t) < 6:
        t.append(o)
    return "grown"


t = [1, 2j]
show(json.dumps, t, default=grow)


def more(o):
    m["n%d" % len(m)] = 1
    del m["z"]
    return len(m)


m = {"a": 1j, "z": 1, "y": 2}
show(json.dumps, m, default=more)
s = "text"
u = {"s": s, "t": [s, s]}
print(json.dumps(u), json.dumps(u), s, u)


# --- weak references
class A:
    def __init__(self, n=0):
        self.n = n


class H(A):
    asked = 0

    def __hash__(self):
        H.asked += 1
        return hash(self.n) if self.n != "bad" else 1 / 0

    def __eq__(self, o):
        return isinstance(o, H) and self.n == o.n


a = A()
r = ref(a)
print(ref(a) is r, ref(a, None) is r, ref(a, print) is r, proxy(a) is proxy(a), type(proxy(a)).__name__, weakref.getweakrefcount(a))
print(r() is a, hash(r) == hash(a), hash(r) == r.__hash__(), r == ref(a), r.__callback__)
old = id(r)
del r
gc.collect()
print(weakref.getweakrefcount(a), ref(a)() is a)
many = [ref(a, lambda _: None) for _ in range(20)]
r = ref(a)
print(ref(a) is r, weakref.getweakrefcount(a), weakref.getweakrefs(a)[0] is r)
del a, many
print(r(), ref(A())())
show(hash, r)
show(ref, 3)
show(ref)
show(ref, A(), None, 1)
show(lambda: type(ref(A(), callback=None)))
h = H(5)
r = ref(h)
print(hash(r), hash(r), H.asked, r == ref(H(5)))
k = H(5)
print(r == ref(k), r != ref(k), {r: 1}[ref(k)])
big, neg = H(2 ** 61 - 2), H(-1)
print(hash(ref(big)), hash(ref(neg)), ref(neg).__hash__())
del h
print(r(), hash(r), H.asked)
q = H("bad")
show(hash, ref(q))
q.n = 1
show(hash, ref(q))


class R(ref):
    def __hash__(self):
        return 42


print(hash(R(q)), R(q) is R(q), type(R(q)) is R)
w = WeakKeyDictionary({k: 1, big: 2})
print(w[k], w[H(5)], k in w, neg in w, len(w), w.get(neg, "none"))
try:
    w[neg]
except KeyError as e:
    print(e.args[0] is ref(neg))
del k
print(len(w), list(w.values()), H(5) in w)
ws = WeakSet([big, neg])
print(big in ws, H(-1) in ws, 3 in ws)


class E:
    def __del__(self):
        print("in __del__", ref(self)() is self)


E()


# --- attrgetter
class P:
    ids = property(operator.attrgetter("_ids"))
    deep = property(operator.attrgetter("a.b"))

    def __getattr__(self, n):
        if n == "missing" or n == "":
            raise AttributeError("no " + repr(n))
        return A(n)


p = P()
print(p.ids.n, operator.attrgetter("x", "y.n")(p)[1], operator.attrgetter("é")(p).n)
show(lambda: type(p.deep))
show(operator.attrgetter("missing"), p)
show(operator.attrgetter(""), p)
show(lambda: type(operator.attrgetter("a.")(p)))
show(operator.attrgetter("n."), A())
show(operator.itemgetter(0))
show(operator.itemgetter(0), [1], 2)
show(operator.itemgetter(0), [1], a=2)
show(operator.methodcaller("m"))
show(operator.methodcaller("upper"), "a", 2)
show(operator.methodcaller("upper"), "a", a=2)
show(operator.attrgetter("n"), A(), a=1)
show(operator.attrgetter("n").__call__, A(1))
show(operator.attrgetter("n").__call__)
show(operator.attrgetter, 3)
show(operator.attrgetter("n"))
show(operator.attrgetter("n"), 1, 2)
print(operator.attrgetter(type("S", (str,), {})("n"))(A(4)))


# --- the MRO of a class with one base
class M(type):
    def mro(cls):
        l = super().mro()
        if cls.__name__ == "X":
            l = [cls, A, object]
        return l


class X(H, metaclass=M):
    pass


class Y(X):
    pass


names = lambda c: [k.__name__ for k in c.__mro__]
print(names(X), names(Y), names(type("T", (H,), {})), names(type("T", (H, D), {})))
show(type, "T", (A, H), {})
show(type, "T", (A, A), {})
