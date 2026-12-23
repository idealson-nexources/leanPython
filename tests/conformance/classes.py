class Animal:
    count = 0
    def __init__(self, name): self.name = name; Animal.count += 1
    def speak(self): return "..."
    def __repr__(self): return f"{type(self).__name__}({self.name!r})"
class Dog(Animal):
    def speak(self): return super().speak() + "woof"
d = Dog("rex"); print(d, d.speak(), Animal.count, [d], {"d": d})
class A:
    def f(self): return ["A"]
class B(A):
    def f(self): return ["B"] + super().f()
class C(A):
    def f(self): return ["C"] + super().f()
class D(B, C):
    def f(self): return ["D"] + super().f()
print(D().f(), [c.__name__ for c in D.__mro__])
class V:
    def __init__(self, x, y): self.x, self.y = x, y
    def __add__(self, o): return V(self.x + o.x, self.y + o.y)
    def __radd__(self, o): return self
    def __mul__(self, k): return V(self.x * k, self.y * k)
    __rmul__ = __mul__
    def __eq__(self, o): return isinstance(o, V) and (self.x, self.y) == (o.x, o.y)
    def __hash__(self): return hash((self.x, self.y))
    def __lt__(self, o): return self.x < o.x
    def __repr__(self): return f"V({self.x}, {self.y})"
    def __bool__(self): return bool(self.x or self.y)
    def __len__(self): return 2
    def __getitem__(self, i): return (self.x, self.y)[i]
    def __contains__(self, v): return v in (self.x, self.y)
    def __neg__(self): return V(-self.x, -self.y)
    def __iadd__(self, o): self.x += o.x; return self
    def __call__(self, *a): return a
v = V(1, 2)
print(v + v, 3 * v, sum([v, v]), v == V(1, 2), v != V(1, 2), {v: 1}[V(1, 2)], bool(V(0, 0)))
print(sorted([V(3, 0), V(1, 0)]), list(v), 2 in v, -v, v(1, 2), max(V(1, 1), V(2, 2)))
v += V(5, 5); print(v)
class P:
    def __init__(self): self._t = 0
    @property
    def t(self): return self._t
    @t.setter
    def t(self, v):
        if v < 0: raise ValueError("neg")
        self._t = v
    @t.deleter
    def t(self): print("del")
    @staticmethod
    def s(a): return a
    @classmethod
    def c(cls): return cls.__name__
p = P(); p.t = 5; print(p.t, P.s(1), p.c(), P.c()); del p.t
try: p.t = -1
except ValueError as e: print(e)
class Desc:
    def __set_name__(self, o, n): self.n = n
    def __get__(self, i, o): return self if i is None else i.__dict__.get(self.n, "unset")
    def __set__(self, i, v): i.__dict__[self.n] = v * 2
class U: a = Desc()
u = U(); print(u.a); u.a = 4; print(u.a, vars(u))
class Meta(type):
    def __new__(m, n, b, ns, **k):
        c = super().__new__(m, n, b, ns); c.tag = n.lower(); return c
    def __call__(cls, *a): print("making", cls.__name__); return super().__call__(*a)
class M(metaclass=Meta): pass
M(); print(M.tag, type(M).__name__)
class Reg:
    subs = []
    def __init_subclass__(cls, **k): cls.subs.append((cls.__name__, k))
class R1(Reg, x=1): pass
print(Reg.subs)
class G:
    def __getattr__(self, n): return "dyn_" + n
    def __setattr__(self, n, v): object.__setattr__(self, n, v + 1)
g = G(); g.a = 1; print(g.a, g.zzz)
T = type("T", (Animal,), {"k": 1}); print(T("x"), T.k)
class It:
    def __init__(self): self.i = 0
    def __iter__(self): return self
    def __next__(self):
        self.i += 1
        if self.i > 3: raise StopIteration
        return self.i
print(list(It()), [*It()], dict(a=1, **{"b": 2}))
print(isinstance(d, (int, Animal)), hasattr(d, "zz"), getattr(d, "zz", 0), callable(d), d.__class__ is Dog)
class S:
    __slots__ = ("a",)
s = S(); s.a = 1
try: s.b = 2
except AttributeError as e: print("slots", e)
class L(list):
    def total(self): return sum(self)
l = L([1, 2]); l.append(3); print(l.total(), len(l), l, isinstance(l, list))
class DD(dict):
    def __missing__(self, k): return k * 2
print(DD()["ab"])
class St(str):
    def shout(self): return self.upper() + "!"
print(St("hi").shout(), St("hi") == "hi")
print(object() == object(), type(1), type(int), type("a") is str)
f = Animal.speak; print(f(d), Dog.speak.__name__, Dog.__qualname__, Dog.__bases__[0].__name__)
# what has no storage of its own is itself all the same
for v in [{1: 2}.keys(), {}.items(), super(Dog, Dog("x")) if Dog.__init__ is not object.__init__ else super(int, 1), property(), slice(1)]:
    l = [v]
    print(type(v).__name__, v is v, l[0] is v, v in l)
