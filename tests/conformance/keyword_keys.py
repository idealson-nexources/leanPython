# Keys of a class derived from str: names of arguments given by **, names of attributes, keys of namespaces.
import sys, functools, types, collections, operator
class K(str):
    def __hash__(self): return 12345
class E(str): pass
def show(x):
    if isinstance(x, dict): return [(type(k).__name__, str.__str__(k), v) for k, v in x.items()]
    return x
def f(**k): return k
def g(a=0, **k): return a, show(k)
def h(a=0): return a
class C:
    def __init__(self, **k): self.k = k
class D(dict): pass
class M(type):
    def __call__(cls, **k): return show(k)
class N(metaclass=M): pass
class New:
    def __new__(cls, *a, **k): return show(k)
class Call:
    def __call__(self, **k): return k
class Sub:
    def __init_subclass__(cls, **k): cls.k = show(k)
def deco(fn):
    @functools.wraps(fn)
    def w(*a, **k): return fn(*a, **k)
    return w
def gen(**k): yield show(k)
two = lambda: {"a": 1, K("a"): 2}
two2 = lambda: {K("a"): 2, "a": 1}
def nm(k): return types.SimpleNamespace(**k).__dict__
def setd(o, d): o.__dict__ = d; return o
def cls_ns():
    c = type("T", (), {"a": 1, K("a"): 2}); return [(type(k).__name__, v) for k, v in c.__dict__.items() if k.__str__() == "a"], c.a
def ini():
    class S(Sub, **two()): pass
    return S.k
class Obj: pass
def upd():
    o = Obj(); o.__dict__.update({"a": 1, K("a"): 2}); return show(o.__dict__), o.a
def updkw():
    o = Obj(); o.__dict__.update(**two()); return show(o.__dict__), o.a
def setitem():
    o = Obj(); o.__dict__[K("a")] = 2; r = getattr(o, "a", "none"); o.a = 3; return show(o.__dict__), r
def assign():
    o = Obj(); o.__dict__ = two(); r = o.a; o.a = 5; return show(o.__dict__), r
def ga():
    o = Obj(); setattr(o, K("a"), 2); return show(o.__dict__), getattr(o, "a", None), getattr(o, K("a"), None)
def glob():
    d = {"a": 1, K("a"): 2}; exec("b = a", d); return d["b"], len(d)
def glob2():
    d = {K("a"): 2}
    try: exec("b = a", d)
    except NameError as e: return str(e)
    return d["b"]
def mapp():
    class Mp:
        def keys(self): return ["a", "a"]
        def __getitem__(self, k): return 1
    return show(f(**Mp()))
def mapd():
    class Mp:
        def keys(self): return ["a", K("a")]
        def __getitem__(self, k): return type(k).__name__
    return show(f(**Mp()))
def types_kept(): return show(f(**{E("a"): 1, K("b"): 2, "c": 3}))
def ident():
    e = E("zz"); return list(f(**{e: 1}))[0] is e
def rep():
    r = types.SimpleNamespace(**two()); return repr(r)
def part():
    p = functools.partial(f, a=5); return show(p(**two()))
def part2():
    p = functools.partial(f, **two()); return show(p.keywords), show(p())
def part3():
    p = functools.partial(f, **two()); return show(p(a=7))
def nt():
    P = collections.namedtuple("P", "a"); return P(**two())
def exc(): raise ValueError(**two())
def two_stars(): return show(f(**{"a": 1}, **{K("a"): 2}))
def lit_star(): return show(f(a=1, **{K("a"): 2}))
def star_lit(): return show(f(**{K("a"): 2}, a=1))
def pos_kw(): return g(1, **{K("a"): 2})
def par(): return g(**two())
def par2(): return g(**two2())
def par3(): return h(**{K("a"): 2})
def par4(): return h(**two())
def odd1(): return sorted([1, 2], **{K("reverse"): True})
def odd2(): return sorted([1, 2], **{"reverse": True, K("reverse"): False})
def odd5(): return print("x", **{"end": "!\n", K("end"): "?\n"})
def odd6(): return "{a}".format(**two())
def odd7(): return "{a}".format(**{K("a"): 2})
def odd8(): return "{a}".format_map({K("a"): 2})
def odd9(): return dict([], **two()).__len__()
def ordd(): return len(collections.OrderedDict(**two())), len(collections.defaultdict(None, **two())), len(D(**two())), len(collections.Counter(**two()))
def lam(): return show((lambda **k: k)(**two()))
def meth(): return show(C(**two()).k)
def cal(): return show(Call()(**two()))
def dec(): return show(deco(f)(**two()))
def gn(): return next(gen(**two()))
def mc(): return operator.methodcaller("m", **two())(types.SimpleNamespace(m=f))
def mcs(): return show(mc())
def ty3(): return type("T", (Sub,), {}, **two()).k
def upd2():
    d = {}; d.update({"a": 1}, **two()); return show(d)
def lru():
    c = functools.lru_cache(lambda **k: len(k)); return c(**two()), c(**{"a": 1}), c.cache_info().currsize
def cp():
    import copy; o = Obj(); o.__dict__.update(two()); return show(copy.copy(o).__dict__)
def ev():
    import threading; r = []; t = threading.Thread(target=lambda **k: r.append(show(k)), kwargs=two()); t.start(); t.join(); return r
def cv():
    import contextvars; return show(contextvars.copy_context().run(f, **two()))
def slots():
    class S: __slots__ = ("a",)
    s = S(); setattr(s, K("a"), 3); return s.a, getattr(s, K("a"))
def dela():
    o = Obj(); o.a = 1; delattr(o, K("a")); return show(o.__dict__)
def vr():
    d = dict.fromkeys(["a", K("a")], 0); return show(d)
def tns():
    seen = {}
    class Meta(type):
        def __new__(m, n, b, ns, **k): seen.update(k=show(k)); return type.__new__(m, n, b, ns)
        def __init__(c, *a, **k): seen["i"] = show(k)
        @classmethod
        def __prepare__(m, *a, **k): seen["p"] = show(k); return {}
    class X(metaclass=Meta, **two()): pass
    return seen
names = "types_kept ident two_stars lit_star star_lit pos_kw par par2 par3 par4 lam meth cal dec gn mcs ini ty3 tns mapp mapd part part2 part3 nt exc rep odd1 odd2 odd5 odd6 odd7 odd8 odd9 ordd upd2 lru ev cv cls_ns upd updkw setitem assign ga dela slots glob glob2 cp vr".split()
def run():
    for n in names:
        try: r = globals()[n]()
        except Exception as e: r = type(e).__name__ + ": " + str(e)
        print(n, r)
    for q in (lambda: show(f(**two())), lambda: New(**two()), lambda: N(**two()), lambda: show(dict(**two())), lambda: show(nm(two()))):
        try: print(q())
        except Exception as e: print(type(e).__name__, e)
run()
print("traced")
sys.settrace(lambda *a: None); run(); sys.settrace(None)
