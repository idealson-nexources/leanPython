# The dicts of instances of a class share their keys: what one of them does to its own must not be seen in the others. Also dict displays, keywords, JSON-like data.
import copy, pickle, sys, gc, weakref, types
class A: pass
class S: __slots__=('x','__dict__')
def mk(*n):
    a=A()
    for i in n: setattr(a,i,i)
    return a
a=mk('a','b','c'); b=mk('a','b','c'); c=mk('b','a','d')
print(vars(a),vars(b),vars(c),vars(a)==vars(b))
del a.b; a.b=1; print(vars(a),vars(b),list(vars(mk('a','b','c'))))
a.__dict__={'z':1,'a':2}; a.q=3; print(vars(a),vars(mk('a','b')))
class D(dict):
    def __setitem__(s,k,v): super().__setitem__(k,v)
    def __missing__(s,k): return 'missing '+k
b.__dict__=D(u=1); b.v=2; print(vars(b),type(vars(b)).__name__,b.u,b.v)
try: b.w
except AttributeError as e: print(e)
d=vars(mk('a','b')); d[1]=2; d[(1,2)]=3; d['c']=4; print(d, list(reversed(d)))
e=mk('a','b'); vars(e)[1]=2; e.c=3; print(vars(e),vars(mk('a','b','c')))
class St(str):
    def __eq__(s,o): return str.__eq__(s,o)
    def __hash__(s): return str.__hash__(s)
f=mk('a','b'); vars(f)[St('c')]=1; f.c=2; print(vars(f),type(list(vars(f))[2]).__name__); print([type(k).__name__ for k in vars(mk('a','b','c'))])
g=copy.copy(mk('a','b','c')); g.d=1; h=copy.deepcopy(g); h.e=1; print(vars(g),vars(h))
i=pickle.loads(pickle.dumps(h)); i.f=2; print(vars(i),vars(h))
class B: pass
i.__class__=B; i.g=1; print(type(i).__name__,vars(i)); j=B(); j.g=1; j.a=2; print(vars(j))
s=S(); s.x=1; s.y=2; s.z=3; t=S(); t.y=1; print(vars(s),vars(t),s.x)
k=mk('a','b','c'); vars(k).clear(); k.c=1; k.a=2; print(vars(k)); vars(k).pop('c'); vars(k).popitem(); print(vars(k)); k.a=1; print(vars(k))
l=mk('a','b','c'); it=iter(vars(l))
print(next(it)); l.d=1
try: next(it)
except RuntimeError as x: print(x)
m=mk('a','b','c'); n=vars(m).copy(); n['x']=1; m.y=2; print(n,vars(m)); vars(m).update(vars(l)); print(vars(m)); vars(m).setdefault('k',1); print(vars(m)|{'a':0})
for r in range(3):
    o=mk(*[chr(97+(r*7+q)%26) for q in range(12)]); 
    for q in list(vars(o))[::2]: delattr(o,q)
    o.a=o.b=1; print(vars(o))
many=mk(*['n%d'%i for i in range(100)]); two=mk(*['n%d'%i for i in range(100)]); two.n5=0; del two.n7; print(len(vars(many)),many.n5,two.n5,hasattr(two,'n7'),many.n7,list(vars(two))==[x for x in vars(many) if x!='n7'])
class Fin:
    def __init__(s,n): s.n=n; s.m=n
    def __del__(s): print('end',s.n, list(vars(s)))
p=Fin(1); p.self=p; del p; gc.collect(); q=Fin(2); del q
u=A(); u.a=weakref.ref(u); u.b=[u]; del u; gc.collect()
def kw(**k): k['z']=1; return k
for x in range(3): print(kw(a=1,b=2),kw(a=3,b=4,c=5),{'a':x,'b':x,**{'c':1}},{'a':x,'a':x+1,'b':0})
v=[{'a':i,'b':i} for i in range(3)]; v[0]['c']=1; del v[1]['a']; v[1]['a']=9; v[2]['d']=1; print(v,{'a':0,'b':1})
def loop(n): return {'p':n,'q':[n],'r':n}
w=[loop(i) for i in range(4)]; w[1].pop('p'); w[2]['s']=1; w[3]['t']=1; print(w,loop(9))
