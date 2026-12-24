# sys.getrefcount(self) in __setitem__: pandas takes 3 or less for a temporary object (`df[...][...] = x`) and warns.
import sys
class F:
    def __init__(self): self.d = {}
    def __setitem__(self, k, v): print(k, sys.getrefcount(self))
    def __getitem__(self, k): return k
    def copy(self): return F()
class M:
    def __init__(self, a):
        self.left = a; self.right = a.copy()
    def attr(self, n): self.left[n] = 1; self.right[n] = 2
    def rhs(self, n): self.right[n] = self.right[n].upper()
    def loop(self):
        for n in ["x", "y"]:
            v = self.right[n]
            if v: self.right[n] = self.right[n].upper()
m = M(F()); m.attr("a"); m.rhs("b"); m.loop()
f = F(); f["local"] = 1
F()["temporary"] = 1
m.right["module"] = 1
[F()][0]["item of a temporary"] = 1
l = [F()]; l[0]["item"] = 1
class N:
    def m(self): return sys.getrefcount(self)
    def __getitem__(self, k): return sys.getrefcount(self)
    def __delitem__(self, k): print("del", sys.getrefcount(self))
    def __add__(self, o): return sys.getrefcount(self)
    def __call__(self): return sys.getrefcount(self)
    def __contains__(self, k): print("in", sys.getrefcount(self))
n = N(); print("method", n.m(), "getitem", n[0], "add", n + 1, "call", n(), "len of temporaries", N().m(), N()[0], N() + 1, N()()); del n[0]; 0 in n
n.__setitem__ = None; F.__setitem__(m.left, "explicit", 1); m.left.__setitem__("method", 1)
