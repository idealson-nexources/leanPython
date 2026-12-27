# values taken out of containers in each way that a list, a dict or a set has, and exceptions handled by generators
import random, weakref, sys, gc
gc.disable()
out = []
class A:
    def __init__(s, n): s.n = n
    def __del__(s): out.append(s.n)
class P: pass
class L(list): pass
class D(dict): pass
class Kept(Exception): pass
def new(names): names[0] += 1; return names[0]
def make(r, d, names):
    k = r.randrange(9 if d else 2)
    if k < 2: return A(new(names))
    kids = [make(r, d - 1, names) for _ in range(r.randrange(1, 4))]
    if k == 2: return kids
    if k == 3: return tuple(kids)
    if k == 4: return dict(enumerate(kids))
    if k in (5, 6):
        o = P() if k == 5 else A(new(names))
        for i, x in enumerate(kids): setattr(o, "abc"[i], x)
        return o
    if k == 7: return L(kids)
    return D(enumerate(kids))
def lists(r, l, names):
    k = r.randrange(12); i = r.randrange(len(l)); j = r.randrange(i, len(l) + 1)
    if k == 0: l[i] = 0
    elif k == 1: del l[i]
    elif k == 2: l.pop(i)
    elif k == 3: l.pop()
    elif k == 4: l.clear()
    elif k == 5: l[i:j] = [make(r, 1, names)]
    elif k == 6: del l[i:j]
    elif k == 7: del l[::2]
    elif k == 8: l[::2] = [0] * len(l[::2])
    elif k == 9:
        x = l[i]; del l[i]; l.append(x); del x; l.reverse()
    elif k == 10: l *= 0
    else: l[i] = make(r, 1, names)
def dicts(r, d, names):
    k = r.randrange(9); i = r.choice(list(d))
    if k == 0: d[i] = 0
    elif k == 1: del d[i]
    elif k == 2: d.pop(i)
    elif k == 3: d.popitem()
    elif k == 4: d.clear()
    elif k == 5: d.update({i: 1})
    elif k == 6: d |= {i: make(r, 1, names)}
    elif k == 7: d.setdefault(i, 5); d[i] = make(r, 1, names)
    else: d.update(dict.fromkeys(d))
def sets(r, names):
    s = {make(r, 0, names)}
    o = P(); o.a = make(r, 1, names); o.b = make(r, 1, names); s.add(o)
    k = r.randrange(4)
    for x in list(s):
        if x is o: break
    del x
    if k == 0: s.remove(o); del o
    elif k == 1: s.discard(o); del o
    elif k == 2:
        s = {o}; del o; s.clear()
    else: s = {o}; del o; s.pop()
    out.append("|")
def fail(r, names, how):
    a = make(r, 1, names); b = make(r, 1, names)
    if how: raise Kept(make(r, 1, names))
    try: raise KeyError(a)
    except KeyError: c = make(r, 0, names); raise Kept(b)
def handled(r, names):
    k = r.randrange(4); how = r.randrange(2)
    try:
        if k == 3: yield 0
        fail(r, names, how)
    except Kept as e:
        if k: yield 1
        out.append("h")
        if k == 2: yield 2
        if r.randrange(2): del e
    out.append("|")
    yield 3
    out.append("end")
def result(r, names): return make(r, 2, names)
def one(seed):
    r = random.Random(seed); names = [0]; out.clear(); k = r.randrange(6)
    if k < 2:
        l = [make(r, 2, names) for _ in range(r.randrange(1, 5))]
        if r.randrange(4) == 0: l = L(l)
        for _ in range(3):
            if l: lists(r, l, names); out.append("|")
    elif k < 4:
        d = {i: make(r, 2, names) for i in range(r.randrange(1, 5))}
        if r.randrange(4) == 0: d = D(d)
        for _ in range(3):
            if d: dicts(r, d, names); out.append("|")
    elif k == 4:
        if r.randrange(2): sets(r, names)
        else: result(r, names); out.append("|")
    else:
        g = handled(r, names); n = r.randrange(5)
        for _ in range(n): next(g, None); out.append("n")
        if r.randrange(2): g.close()
        del g
    return k, out[:]
if __name__ == "__main__":
    first, last = (int(x) for x in sys.argv[1:]) if len(sys.argv) > 2 else (0, 500)
    for s in range(first, last): print(s, *one(s))
