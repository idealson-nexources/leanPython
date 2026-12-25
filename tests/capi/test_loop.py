# A call of C that does not end: what it releases goes when nothing else has it any more.
import gc, sys, threading
from loop import loop, look, inside

class O:
    alive = most = 0
    def __init__(self): self.body = bytearray(20000); O.alive += 1; O.most = max(O.most, O.alive)
    def __del__(self): O.alive -= 1

def by_frame():
    o = O(); look()
    return 1
def by_frame_error():
    o = O()
    try: look(); raise ValueError(o)
    except ValueError as e: return e.__traceback__.tb_lineno
def by_generator():
    def g(o): look(); yield o
    return next(g(O()))
kinds = dict(tuple=lambda: (O(), 1), list=lambda: [O()], dict=lambda: {1: O()}, set=lambda: {O()}, frozenset=lambda: frozenset([O()]), object=O, nested=lambda: ([O()], {2: (O(),)}),
             method=lambda: O().__init__, frame=by_frame, frame_error=by_frame_error, generator=by_generator)

def turns(make, n):
    kept, left = [None], [n]
    def turn():
        # had until the next turn: C releases it before we do
        kept[0] = make(); left[0] -= 1
        return kept[0] if left[0] else None
    return turn
def check(name, use):
    gc.collect(); O.most = O.alive = 0
    use(); most = O.most; globals().update(kept=None); gc.collect()
    print(name, "few at a time" if most <= 100 else f"{most} at a time", O.alive)

for name, make in kinds.items(): check(name, lambda: loop(turns(make, 2000)))
# the same with global variables
def turn():
    global kept, left
    kept = make(); left -= 1
    return kept if left else None
for name, make in kinds.items(): left = 2000; check(name + ", global", lambda: loop(turn))
# a loop called by a loop, again and again
for name in "tuple", "frame", "object":
    def outer():
        n = [30]
        def turn(): loop(turns(kinds[name], 150)); look(); n[0] -= 1; return (O(),) if n[0] else None
        loop(turn)
    check("in another, " + name, outer)
def both():
    ts = [threading.Thread(target=loop, args=(turns(kinds[k], 1500),)) for k in ("tuple", "frame", "list")]
    for t in ts: t.start()
    for t in ts: t.join()
check("in threads", both)

# many that something has: all of them stay
have = []
def keep():
    have.append((O(), len(have)))
    return have[-1] if len(have) < 3000 else None
loop(keep); print("had", len(have), O.alive, sum(t[1] for t in have)); have.clear(); gc.collect(); print(O.alive)

# what C reads in objects that it has released, but that the program has
things = [b"some bytes " * 3, "un texte é " * 3, ("in a tuple", 2), ["in a list", 3]]
def given(i): return things[i]
def others():
    loop(turns(kinds["tuple"], 700)); loop(turns(kinds["frame"], 700)); gc.collect()
    n = [700]
    def turn(): n[0] -= 1; given(n[0] % 4); look(); return things[n[0] % 4] if n[0] else None
    loop(turn)
    return 0
r = inside(given, others)
print(r[0], r[0] == r[1:5], r[5])
def deep(n): return r if n == 0 else deep(n - 1)
def calls():
    # frames that still run, looked at by C before many others that are over
    look(); a = "a"; loop(turns(kinds["frame"], 500)); look()
    return a, sys._getframe().f_code.co_name, sorted(sys._getframe().f_locals)
print(calls(), O.alive)
def gen():
    look(); x = yield 1
    look(); yield x, sorted(sys._getframe().f_locals)
gs = [gen() for _ in range(200)]
for g in gs: next(g)
loop(turns(kinds["frame"], 500)); look()
print([g.send(i) for i, g in enumerate(gs)][-1], gs[7].gi_frame.f_lineno)
