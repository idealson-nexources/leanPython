import datetime
import gc
import weakref
from derived import *

cases = [(F, 2.5), (FO, -3.5), (C, 1.5 - 2j), (I, 0), (I, 7), (I, -2 ** 70), (S, "ab"), (S, ""), (S, "é"), (S, "a€"), (S, "x\U0001f600"), (B, b"a\0b"), (B, b""),
         (T, (1, "x")), (T, ()), (L, [1, 2, 3]), (D, {"a": 1, "b": 2}), (Z, {4, 5})]
for t, x in cases:
    class P(t):
        pass
    for c in t, P:
        v = c(x)
        print(c.__name__, repr(v), v == x, look(v) == look(x) or (look(v), look(x)), isinstance(v, type(x)), len(v) if hasattr(v, "__len__") else hash(v) == hash(x))
        if t in (F, FO, C, B, T):
            w = make(c, x)
            print("  made", type(w).__name__, repr(w), w == x, look(w), bool(w))
    p = P(x)
    p.name = 3
    print("  attribute", p.name, look(p) == look(x))
for t in F, FO:
    w = twice(t, 1.25)
    print(w, w + 1, float(w), w * w, look(w), {w: 1}[2.5], round(w), "%.3f" % w, f"{w:.1f}", w.is_integer())
print(I(5) + 1, [10, 20, 30][I(1)], S("ab") + "c", {S("k"): 1}["k"], S("ab").upper(), "-".join([S("a"), S("b")]), B(b"ab") + b"c", T((1, 2)) + (3,), sorted(T((3, 1))))
l = L([1])
l.append("z"); print(look(l)); l.extend(range(5)); print(look(l), l); del l[1:]; print(look(l), l); l.clear(); print(look(l))
d = D(a=1); d["b"] = 2; print(look(d), d); d.pop("a"); print(look(d)); d.clear(); print(look(d))
z = Z("abc"); z.add(1); print(look(z)); z.clear(); print(look(z))
utc = datetime.timezone.utc
class PDay(Day): pass
for c in Day, PDay:
    v = c(2024, 2, 29, 13, tzinfo=utc)
    print(repr(v), look(v), v == datetime.datetime(2024, 2, 29, 13, tzinfo=utc), look(c(1999, 1, 2)))
# items are released with the object, cycles are found
class O: pass
class PT(T): pass
class PL(L): pass
for c in PT, PL:
    o = O(); r = weakref.ref(o); v = c([o]); del o; print(r() is v[0]); del v; print(r())
    o = O(); r = weakref.ref(o); o.v = c([o]); del o; gc.collect(); print(r())
for i in range(20000): S("some text"); B(b"x" * 100); T((i, i)); F(i); L([i])
print("done")
