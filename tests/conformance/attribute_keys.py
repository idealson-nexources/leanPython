# getattr, setattr, delattr and hasattr with a name of a class derived from str.
import sys
class K(str):
    def __hash__(self): return 12345
class E(str): pass
class CI(str):
    def __hash__(self): return hash(self.lower())
    def __eq__(self, o): return self.lower() == o.lower()
def show(d): return [(type(k).__name__, str.__str__(k), v) for k, v in d.items()]
def T(f):
    try: return f()
    except Exception as e: return type(e).__name__ + ": " + str(e)
class O: b = 7
class S: __slots__ = ("a",)
class Log:
    def __getattr__(self, n): return "get", type(n).__name__, str.__str__(n)
    def __setattr__(self, n, v): seen.append(("set", type(n).__name__, v))
    def __delattr__(self, n): seen.append(("del", type(n).__name__))
class GA:
    def __getattribute__(self, n): return "ga", type(n).__name__
seen = []
def both(k, name):
    print("==", k.__name__, name)
    o = O(); print(T(lambda: setattr(o, name, 1)), show(o.__dict__)); print(T(lambda: setattr(o, k(name), 2)), show(o.__dict__))
    print(T(lambda: getattr(o, name)), T(lambda: getattr(o, k(name))), T(lambda: hasattr(o, k(name))), T(lambda: getattr(o, k(name), "none")))
    print(T(lambda: delattr(o, k(name))), show(o.__dict__)); print(T(lambda: delattr(o, k(name))), show(o.__dict__))
    print(T(lambda: getattr(O(), k("b"))), T(lambda: getattr(O, k("b"))), T(lambda: getattr(O(), k("__class__"))), T(lambda: getattr(sys, k("path"))) == sys.path)
    s = S(); s.a = 1; print(T(lambda: setattr(s, k("a"), 3)), s.a, T(lambda: getattr(s, k("a"))), T(lambda: delattr(s, k("a"))))
    l = Log(); print(T(lambda: getattr(l, k(name)))); T(lambda: setattr(l, k(name), 1)); T(lambda: delattr(l, k(name))); print(seen); seen.clear()
    print(T(lambda: getattr(GA(), k(name))))
    print(T(lambda: object.__getattribute__(O(), k("b"))), T(lambda: object.__setattr__(o, k("z"), 1)), show(o.__dict__), T(lambda: object.__delattr__(o, k("z"))), show(o.__dict__))
    c = type("C", (), {}); print(T(lambda: setattr(c, k("q"), 1)), [(type(x).__name__, v) for x, v in vars(c).items() if x == "q"], T(lambda: c.q), T(lambda: getattr(c, k("q"))), T(lambda: c().q))
    print(T(lambda: getattr(5, k("real"))), T(lambda: setattr(5, k("zz"), 1)))
both(E, "a"); both(K, "a"); both(CI, "a"); both(CI, "A")
d = type("D", (), {"a": 1, K("a"): 2}); print(d.a, T(lambda: getattr(d, K("a"))), T(lambda: getattr(d(), K("a"))))
