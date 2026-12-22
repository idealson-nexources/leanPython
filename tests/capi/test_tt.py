import tt, gc, inspect, weakref
def t(f, *a, **k):
    try: r = f(*a, **k)
    except BaseException as e: r = (type(e).__name__, str(e))
    print(r)
P = tt.Pt
print(P, P.__name__, P.__module__, P.__doc__, P.__text_signature__, P.__mro__, P.__basicsize__, P.__dictoffset__, P.__weakrefoffset__, hex(P.__flags__))
print(sorted(P.__dict__))
p = P(3, 2.5, o=[1])
print(p, repr(p), str(p), p.x, p.d, p.ob, p.ox, p.s, p.dbl, p.trip, hash(p), len(p), bool(p), list(p), p[1], p[-1], 4 in p)
p.x = 5; p.dbl = 20; print(p)
t(setattr, p, 'd', 1); t(setattr, p, 'x', 'a'); t(setattr, p, 'trip', 1); t(delattr, p, 'dbl'); t(delattr, p, 'x')
del p.ox; t(getattr, p, 'ox'); print(p.ob); t(delattr, p, 'ox')
p.new = 4; print(p.__dict__, p.new, vars(p)); p.__dict__ = {'z': 1}; print(p.z)
print(p + p, p == p, p != p, p < P(100), p == 3); t(lambda: p + 1); t(lambda: 1 + p); t(lambda: p < 3); t(lambda: p * 2); t(lambda: p[100])
print(p(1, 2, a=3), p()); p.x = -1; t(len, p); p.x = 3
for n, a, k in [('no',(),{}),('no',(1,),{}),('o',(1,),{}),('o',(),{}),('var',(1,2),{}),('var',(),{'a':1}),('kw',(1,),{'b':2}),('fast',(1,2),{}),('fast',(),{}),('fastkw',(1,),{'q':1}),('cls',(1,),{}),('st',(1,),{}),('err',(),{})]:
    t(getattr(p, n), *a, **k)
print(P.no, p.no.__doc__, p.no.__text_signature__, P.var.__doc__, P.x, P.dbl, P.dbl.__doc__, P.x.__doc__, P.__init__, P.__add__, P.cls.__self__, P.__dict__['cls'], type(P.st))
print(inspect.signature(P.no), inspect.signature(tt.it), tt.it.__self__ is tt, tt.it.__module__, tt.it)
t(P.no, 1); t(P.no); t(P.__add__, 1, 2); t(P.__new__); t(P.__new__, int); t(object.__new__, P); t(P, 'a'); t(P, y=1); t(setattr, P, 'q', 1)
print(tt.slots(p)); print(tt.slots(5)); print(tt.slots([1, 2])); print(tt.slots('ab')[3:]); print(tt.slots({1: 2}))
class S(P):
    def __len__(self): return 42
    def __repr__(self): return 'S!'
    def __add__(self, o): return 'add'
    def hello(self): return self.x
s = S(9); s.attr = 1
print(s, len(s), s + s, s + p, s.hello(), s.x, s.attr, s.__dict__, tt.getx(s), isinstance(s, P), S.__basicsize__ >= P.__basicsize__, s.no(), S.__mro__)
print(tt.slots(s)); S.__len__ = lambda self: 43; S.__call__ = lambda self: 'called'; print(tt.slots(s)); del S.__call__; del S.__len__; print(tt.slots(s))
class Q(S):
    def __init__(self, *a): super().__init__(*a); self.x += 1
    def __new__(cls, *a): o = super().__new__(cls); o.tag = 'new'; return o
q = Q(1); print(q.x, q.tag, q, P.__repr__(q), super(Q, q).__repr__())
class W: 
    def __len__(self): return 3
    def __repr__(self): return 'W'
    def __eq__(self, o): return 'eq'
    def __call__(self): raise ValueError('no')
    def __getitem__(self, i): return i
print(tt.slots(W()))
i = tt.it(3); print(list(i), iter(i) is i, next(i, 'end')); t(type(i)); t(lambda: type('X', (type(i),), {}))
H = tt.Hp; h = H(5); print(H, H.__module__, H.__doc__, str(h), h.v, h(1, 2), h(1, a=2), h.defcls()); 
class K(H): __slots__ = ('w',)
k = K(6); k.w = 1; print(k.w, k.v, str(k), k(), k.defcls() is H); t(setattr, k, 'zz', 1); H.extra = 5; print(k.extra)
print(tt.info(P), tt.info(H)[:3], tt.info(int), tt.info(S)[0])
print(tt.flags(tt.it)[0], tt.flags(tt.it)[1] is tt, tt.flags([].append)[1])
n = tt.freed(); del p; print(tt.freed() - n); r = weakref.ref(s); print(r() is s); del s; print(r(), tt.freed() - n); del h; print(tt.freed() - n)
a = P(); a.ob = a; r = weakref.ref(a); del a; gc.collect(); print(r(), tt.freed() - n)
b = P(); b.ob = b2 = P(); b2.back = b; del b, b2; gc.collect(); print(tt.freed() - n)
l = [P(i) for i in range(5)]; print(sorted(l, reverse=True)[0], max(l), {P(1): 2}[P(1)]); x = l[0]; print(x is l[0], id(x) == id(l[0]))
