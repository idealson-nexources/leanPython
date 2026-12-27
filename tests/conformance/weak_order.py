# Weak references with a callback, first alone, then beside `__del__`: the order in which the values of a container end shows as long as such an object lives, not before
# nor after (`watched`, `VM/Value.lean`). A callback may let other values go, and look at new ones.
import gc, sys, weakref
gc.disable()
# values drawn at random, let go in several ways: the numbers of the objects and of the callbacks, in their order
import random
out = []
refs = {}
class W: pass
def told(r, n):
    out.append(n); del refs[n]
    if n % 7 == 0: x = [A(1000 + n), (A(2000 + n), 1), {1: A(3000 + n)}]; del x
class F:
    def __init__(s, n): s.n = n
    def __del__(s): out.append(-s.n)
mixed = False
def A(n):
    if mixed and n % 3 == 0: return F(n)
    o = W(); refs[n] = weakref.ref(o, lambda r: told(r, n)); return o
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
    mixed = True
    for s in range(first, last): print(s, *one(s))
