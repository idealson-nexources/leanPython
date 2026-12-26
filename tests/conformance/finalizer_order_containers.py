# In which order the values that a dict, an object, a list, a frame or a generator held are finalized, and which weak references have their callback.
import weakref, sys, gc
gc.disable()
class A:
    def __init__(s, n, *kids): s.n = n; s.kids = kids
    def __del__(s): print(s.n, end=" ")
class P:
    pass
def cb(n): return lambda r: print("cb" + str(n), end=" ")
def t(f): print(f.__name__, end=": "); f(); print()
def tree(): l = [A(1, A(2), A(3)), A(4, A(5), A(6))]; del l
def dtree(): l = {1: A(1, A(2), A(3)), 2: A(4, A(5), A(6))}; del l
def selfref(): x = P(); x.r = weakref.ref(x, cb(1)); del x
def two(): a = P(); b = P(); l = [weakref.ref(a, cb("a")), a, weakref.ref(b, cb("b")), b]; del a, b; del l
def twod(): a = P(); b = P(); l = {1: a, 2: weakref.ref(a, cb("a")), 3: weakref.ref(b, cb("b")), 4: b}; del a, b; del l
def attrs(): o = P(); o.a = A(1); o.b = [A(2), A(3)]; o.c = {"x": A(4), "y": A(5)}; o.d = P(); o.d.x = A(6); o.d.y = A(7); del o
def rebind():
    l = {1: A(1), 2: A(2)}; l = None; print("|", end=" "); d = P(); d.x = A(3); d.y = A(4); d = 0
def globs():
    exec("d = {1: A(1), 2: A(2)}\nd = 3\nprint('|', end=' ')\nd = {1: A(1), 2: A(2)}\ndel d", globals())
def clos():
    a = A(1); b = A(2)
    def g(): return a, b
    del g
def clos2():
    def mk():
        a = A(1); b = A(2)
        return lambda: (a, b)
    x = mk(); del x
def excs():
    def h(): c = A("c"); d = A("d"); raise KeyError
    def g(): a = A("a"); b = A("b"); h(); 
    try: g()
    except KeyError as e: print("in", end=" ")
    print("out", end=" ")
def excs2():
    def h(): c = A("c"); d = A("d"); raise KeyError
    def g():
        a = A("a"); b = A("b")
        try: h()
        except KeyError: x = A("x"); y = A("y"); raise ValueError
    try: g()
    except ValueError: pass
    print("out", end=" ")
def exc3():
    def g(): a = A(1); b = A(2); raise KeyError
    e = None
    try: g()
    except KeyError as x: e = x
    print("|", end=" "); del e
def exfin():
    def g(): a = A(1); b = A(2); raise KeyError
    try:
        try: g()
        finally: print("fin", end=" ")
    except KeyError: pass
def gens():
    def g(p, q): a = A(1); b = A(2); yield; raise KeyError
    x = g(A("p"), A("q")); del x; print("|", end=" ")
    x = g(A("p"), A("q")); x.close(); print("|", end=" "); del x; print("|", end=" ")
    x = g(A("p"), A("q")); next(x)
    try: next(x)
    except KeyError: print("|", end=" ")
    print("|", end=" ")
    x = g(A("p"), A("q")); next(x)
    try: x.throw(ValueError)
    except ValueError: print("|", end=" ")
def genfin():
    def g():
        a = A(1); b = A(2)
        try: yield
        finally: print("fin", end=" ")
    x = g(); next(x); del x
def gennest():
    def g(): a = A(1); b = A(2); yield from h()
    def h(): c = A(3); d = A(4); yield
    x = g(); next(x); del x
def coro():
    async def g(): a = A(1); b = A(2); await h()
    class h:
        def __await__(s): yield
    x = g(); x.send(None); del x
def meth(): m = A(1, A(2), A(3)).__del__; del m
def subl():
    class L(list): pass
    l = L([A(1), A(2)]); l.x = A(3); l.y = A(4); del l
def subd():
    class L(dict): pass
    l = L({1: A(1), 2: A(2)}); l.x = A(3); l.y = A(4); del l
def slotd():
    class L: __slots__ = ("a", "b", "__dict__")
    l = L(); l.x = A(3); l.b = A(2); l.a = A(1); l.y = A(4); del l
def wvd():
    d = weakref.WeakValueDictionary(); a = P(); d[1] = a; l = [d, a]; del d, a; del l
def deepl():
    x = None
    for i in range(100000): x = [x]
    del x; print("ok", end="")
def many():
    global A; l = {i: P() for i in range(5)}
    for i in l: l[i].x = A(i)
    del l
def with_():
    class C:
        def __enter__(s): return s
        def __exit__(s, *a): print("exit", end=" "); return True
    def g(): a = A(1); b = A(2); 1/0
    with C(): g()
    print("|", end=" ")
for f in tree, dtree, selfref, two, twod, attrs, rebind, globs, clos, clos2, excs, excs2, exc3, exfin, gens, genfin, gennest, coro, meth, subl, subd, slotd, wvd, deepl, many, with_: t(f)


# values drawn at random, let go in several ways: the numbers of the objects and of the callbacks, in their order
import random
out = []
class A:
    def __init__(s, n): s.n = n
    def __del__(s): out.append(s.n)
class P: pass
class S: __slots__ = ("a", "b", "c", "__weakref__")
class L(list): pass
class D(dict): pass
def make(r, d, names):
    k = r.randrange(12 if d else 3)
    if k == 0: return r.randrange(100)
    if k in (1, 2): names[0] += 1; return A(names[0])
    kids = [make(r, d - 1, names) for _ in range(r.randrange(4))]
    if k == 3: return kids
    if k == 4: return tuple(kids)
    if k == 5: return {i: x for i, x in enumerate(kids)}
    if k == 6: return {str(i): x for i, x in enumerate(kids)}
    if k in (7, 8):
        o = P() if k == 7 else A(names.__setitem__(0, names[0] + 1) or names[0])
        for i, x in enumerate(kids): setattr(o, "abcd"[i], x)
    elif k == 9:
        o = S()
        for i, x in enumerate(kids): setattr(o, "cab"[i], x)
    elif k == 10: o = L(kids); o.x = make(r, d - 1, names)
    else: o = D(enumerate(kids)); o.x = make(r, d - 1, names)
    if r.random() < .3:
        names[0] += 1; n = names[0]; w = weakref.ref(o, lambda _, n=n: out.append("cb%d" % n))
        return [w, o] if r.random() < .5 else [o, w]
    return o
def fun(r, names, end):
    a = make(r, 2, names); b = make(r, 1, names); c = make(r, 2, names)
    if end == 1: raise KeyError
    if end == 2: yield 1
def fin(r, names, how):
    a = make(r, 2, names); b = make(r, 1, names); c = make(r, 2, names)
    if how: raise KeyError
def one(seed):
    r = random.Random(seed); names = [0]; out.clear()
    k = r.randrange(6)
    if k == 0: x = make(r, 3, names); del x
    elif k == 1: x = make(r, 3, names); x = 1
    elif k == 2: fin(r, names, 0)
    elif k == 3:
        try: fin(r, names, 1)
        except KeyError: pass
    elif k == 4: x = fun(r, names, 2); next(x); del x
    else: x = fun(r, names, 2); next(x); x.close()
    return k, out[:]
if __name__ == '__main__':
    first, last = map(int, sys.argv[1:3]) if len(sys.argv) > 2 else (0, 500)
    for s in range(first, last): print(s, *one(s))
