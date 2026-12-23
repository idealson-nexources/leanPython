import reuse, sys
print(list(reuse.pairs()))
for k, v in reuse.pairs(): print(k, v)
a, b, *c = reuse.pairs(); print(a, b, c)
for s in "abc", "", "é", "日本", "x" * 100:
    t = reuse.text(s); print(type(t).__name__, t == s, len(t), t + "!", {t: 1}[s]); del t
class C(metaclass=reuse.Meta): x = 1
class D(C, metaclass=reuse.Meta): __slots__ = ("a",)
print(reuse.name(C), reuse.name(D), D.x, C().x, D.__basicsize__ > 16)
for i in range(9): print(reuse.again(i), end=" ")
print(reuse.digits() == 1 + (5 << 60), reuse.digits())
print(reuse.named(option=3), reuse.named(1, other=2, option=4), reuse.named(**{"option": 5}))
p = reuse.pairs(); print(getattr(p, "nothing", 7), hasattr(p, "nothing"))
try: p.nothing
except SystemError: print("SystemError")
class D:
    def __del__(self): seen.append(1)
seen = []; reuse.keep(D()); print(reuse.drop(seen), seen)
d = {1: 2, 3: 4}; v = reuse.views(d); print(v, len(v[2]), 3 in v[0], sorted(v[2]), v[0] & {1}); d[5] = 6; print(v[1])
del v; print(sys.getrefcount(d)); print(reuse.lasting(), reuse.lasting(), (), "a")
E = reuse.early([1]); print(E.__name__, E.early, "early" in E.__dict__, E.__mro__)
