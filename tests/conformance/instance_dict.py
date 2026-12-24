"""`__dict__` of an instance: set to itself, to that of another object, put aside and set again."""


class A:
    def __del__(self):
        print("deleted", self.__dict__)


class S:
    __slots__ = "slot", "__dict__"

    def __init__(self):
        self.slot = "in a slot"

    def __del__(self):
        print("deleted", self.slot, self.__dict__)


class E(Exception):
    pass


for cls in A, S, E:
    print("==", cls.__name__)
    a = cls()
    a.x = 1
    a.__dict__ = a.__dict__
    print(a.x, a.__dict__)
    a.__dict__ |= {"y": 2}
    print(a.x, a.y, a.__dict__)

    # put aside, replaced, set again
    saved = a.__dict__
    a.__dict__ = {"z": 3}
    print(saved, a.__dict__, hasattr(a, "x"), a.z)
    saved["w"] = 4
    a.v = 5
    print(saved, a.__dict__, hasattr(a, "w"))
    a.__dict__ = saved
    print(a.__dict__, a.w, hasattr(a, "z"), a.__dict__ is saved)
    del saved

    # two objects with one dict, and then each with its own
    b = cls()
    b.__dict__ = a.__dict__
    b.n = 6
    print(a.n, a.__dict__ is b.__dict__)
    a.__dict__ = b.__dict__
    print(a.n, b.n, a.__dict__ is b.__dict__)
    a.__dict__ = {"own": 7}
    print(a.__dict__, b.__dict__)
    a.__dict__, b.__dict__ = b.__dict__, a.__dict__
    print(a.__dict__, b.__dict__)
    b.__dict__.clear()
    print(a.__dict__, b.__dict__)
    a = b = None


class Item:
    def __init__(self, name):
        self.name = name

    def __del__(self):
        print("item", self.name, "deleted")


# what only the old dict held is deleted at once
c = A()
c.item = Item(1)
c.__dict__ = {}
print("replaced")
c.item = Item(2)
old = c.__dict__
c.__dict__ = {}
print("replaced, but held")
del old
print("no longer held")
c.item = Item(3)
del c.__dict__
print(c.__dict__)
del c


class Restores:
    """The attributes are those of before after a `with` block."""
    def __enter__(self):
        self.stack = [self.__dict__]
        self.__dict__ = self.__dict__.copy()
        return self

    def __exit__(self, *_):
        self.__dict__ = self.stack[0]


r = Restores()
r.value = 1
with r:
    r.value = 2
    r.more = 3
    print(sorted(set(r.__dict__) - {"stack"}), r.value)
print(sorted(set(r.__dict__) - {"stack"}), r.value)


def f():
    pass


f.a = 1
f.__dict__ = f.__dict__
d = f.__dict__
f.__dict__ = {"b": 2}
print(d, f.b, hasattr(f, "a"))
f.__dict__ = d
print(f.a, f.__dict__)


# ------------------------------------------------------------------ shorter cases
class X: pass
x=X(); x.a=1; x.__dict__ |= {'b':2}; print(vars(x))
x=X(); x.a=1; x.__dict__ = x.__dict__; print(vars(x), x.__dict__ is x.__dict__)
x=X(); x.a=1; d=x.__dict__; x.__dict__ = dict(d); x.c=3; print(d, vars(x))
x=X(); y=X(); x.a=1; y.__dict__=x.__dict__; y.b=2; print(vars(x), x.__dict__ is y.__dict__)
x=X(); x.a=1; vars(x).update(z=5); x.__dict__.clear(); x.q=1; print(vars(x))
class S(dict): pass
s=S(k=1); s.__dict__=s; print(s.k); s.m=2; print(s)


import ast
import collections
import copy
import functools
import gc
import pickle
import types
class X: pass
class Say:
    def __init__(s,n): s.n=n
    def __del__(s): print("  gone",s.n)
def t(f):
    try: r=f()
    except Exception as e: r=f"{type(e).__name__}: {e}"
    print(f.__name__, r)
# held by an iterator or a view
def it():
    x=X(); x.a=1; x.b=2; i=iter(x.__dict__); v=x.__dict__.items(); next(i); x.__dict__={"c":3}; x.d=4
    return list(i), list(v), vars(x)
t(it)
def it2():
    x=X(); x.a=1; i=iter(x.__dict__.values()); x.__dict__={}; x.d=4; return list(i), vars(x)
t(it2)
def dele():
    x=X(); x.a=1; d=x.__dict__; del x.__dict__; x.b=2; r=d,vars(x),d is x.__dict__; del x.__dict__; return r,vars(x),hasattr(x,"b")
t(dele)
def dele2():
    x=X(); x.a=Say(1); del x.__dict__; print("  deleted"); x.a=Say(2); d=x.__dict__; del x.__dict__; print("  held"); del d; print("  end"); return vars(x)
t(dele2)
class SL:
    __slots__="s","__dict__"
def slots():
    x=SL(); x.s=1; x.a=2; d=x.__dict__; x.__dict__={"q":1}; x.t=5; r=x.s,d,vars(x); x.__dict__=d; return r,x.s,vars(x)
t(slots)
def shared():
    x=X(); y=X(); x.a=1; y.__dict__=x.__dict__; x.__dict__={"n":0}; y.b=2; r=vars(x),vars(y); z=X(); z.__dict__=y.__dict__; y.__dict__={}; z.c=3; return r,vars(x),vars(y),vars(z)
t(shared)
class S(dict):
    def __repr__(s): return "S"+dict.__repr__(s)
    def __setitem__(s,k,v): dict.__setitem__(s,k,("set",v))
    def __del__(s): print("  gone S", dict(s))
def sub():
    x=X(); s=S(k=1); x.__dict__=s; x.a=2; r=x.k,x.a,x.__dict__ is s,type(x.__dict__).__name__,repr(vars(x)); s["b"]=3; r+=(x.b,); del s; print("  still"); x.__dict__={}; print("  replaced"); return r,vars(x)
t(sub)
def subslots():
    x=SL(); s=S(k=1); x.__dict__=s; x.s=5; r=x.s,x.k,x.__dict__ is s; x.__dict__={"z":1}; return r,x.s,vars(x)
t(subslots)
class AD(dict):
    def __init__(s,*a,**k): super().__init__(*a,**k); s.__dict__=s
def attrdict():
    a=AD(x=1); a.y=2; a["z"]=3; return a,a.x,a.z,a.__dict__ is a,copy.copy(a),dict(a)
t(attrdict); gc.collect()
def exc():
    e=ValueError("m"); e.a=1; d=e.__dict__; e.__dict__={"b":2}; e.c=3; r=d,vars(e),e.args,e.__reduce__(); f=pickle.loads(pickle.dumps(e)); return r,vars(f)
t(exc)
def excdel():
    e=ValueError("m"); e.a=1
    del e.__dict__
t(excdel)
def exc3():
    e=ValueError("m"); e.a=1; e.__dict__ |= {"b":2}; return vars(e)
t(exc3)
for name,mk in ("partial",lambda: functools.partial(int)),("odict",lambda: collections.OrderedDict(a=1)),("ast",lambda: ast.Name("a")),("func",lambda: (lambda: 0)):
    print(name)
    def basic():
        p=mk(); p.v=1; d=p.__dict__; n={"w":2}; p.__dict__=n; p.u=3; r=d,n,vars(p),p.__dict__ is n; p.__dict__=d; return r,vars(p),p.__dict__ is d
    t(basic)
    def ior():
        p=mk(); p.v=1; p.__dict__|={"w":2}; p.__dict__=p.__dict__; return vars(p)
    t(ior)
    def delete():
        p=mk(); p.v=1; del p.__dict__; return vars(p)
    t(delete)
    def wrong():
        p=mk(); p.__dict__=5
    t(wrong)
    def subd():
        p=mk(); s=S(k=1); p.__dict__=s; return p.k, p.__dict__ is s
    t(subd)
def ns():
    n=types.SimpleNamespace(a=1); n.__dict__={}
t(ns)
def mod():
    m=types.ModuleType("m"); m.__dict__={}
t(mod)
def modc():
    class M(types.ModuleType): pass
    m=M("m"); m.a=1; m.__dict__={}
t(modc)
def obj():
    object().__dict__={}
t(obj)
def many():
    x=X()
    ds=[]
    for i in range(5): x.i=i; ds.append(x.__dict__); x.__dict__=dict(x.__dict__)
    x.i="x"; return ds,vars(x)
t(many)
def cls():
    x=X(); x.a=1; x.__dict__={"b":2}
    class Y: pass
    x.__class__=Y; x.c=3; return vars(x), copy.copy(x).__dict__, copy.deepcopy(x).__dict__, x.__reduce_ex__(2)[2]
t(cls)
def ex():
    x=X(); x.a=1
    for k in x.__dict__: x.__dict__={"new":k}
    return vars(x)
t(ex)


# functions, and the dict of another object
def f(): pass
class S(dict): pass
f.a = 1; s = S(b=2); f.__dict__ = s; print(f.__dict__ is s, f.b, hasattr(f, "a")); f.c = 3; print(s, gc.get_referents(f).count(s))
x = X(); x.q = 1; f.__dict__ = x.__dict__; x.__dict__ = S(w=1); print(f.__dict__, x.__dict__, f.q); f.r = 5; print(vars(f), vars(x))
f.__dict__ = s; f.__dict__ = f.__dict__; print(f.__dict__ is s); del f.b; print(s)
for _ in range(300): f.c
f.__dict__ = {"c": 8}
for _ in range(300): r = f.c
print(r, s)

# the class written in C that gives a dict decides, wherever it is
class Base: pass
for C in Exception, collections.OrderedDict, functools.partial, ast.AST:
    for D in type("D", (Base, C), {}), type("D", (C, Base), {}):
        x = D(int) if C is functools.partial else D()
        x.a = 1; x.__dict__ = {"b": 2}
        try: del x.__dict__
        except TypeError as e: print(C.__name__, e, vars(x))
        else: print(C.__name__, "deleted", vars(x))
