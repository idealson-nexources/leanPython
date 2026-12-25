# Lists, bytes, heaps, dicts, decimals: many small operations, told by a digest after each part
import random, array, collections, heapq, bisect, itertools, sys, codecs
from decimal import *
random.seed(5)
import hashlib
h=hashlib.md5()
def p(*a): h.update(repr(a).encode())
def part(name): print(name, h.hexdigest()[:16])
for mk in (list, bytearray, lambda x: array.array('H', x)):
    for r in range(400):
        n=random.randrange(12); o=mk([random.randrange(256) for _ in range(n)]); keep=o[:]
        i,j=(random.choice([None]+list(range(-14,15))) for _ in 'ij'); k=random.choice([None,1,1,2,-1,-2,3])
        xs=mk([random.randrange(256) for _ in range(random.randrange(5))])
        for f in range(4):
            x=o[:]
            try:
                if f==0: x[i:j:k]=xs
                elif f==1: del x[i:j:k]
                elif f==2: x[i:j]=x
                else: del x[i or 0]
            except (ValueError,IndexError) as e: p(str(e))
            p(x, o)
        assert o==keep
part('slices')
class D:
    def __init__(s,l): s.l=l
    def __del__(s): log.append(len(s.l))
log=[]; l=[]; l[:]=[D(l) for _ in range(4)]+[1,2]
del l[1:3]; p(log); l[0:1]=[7,8,9]; p(log); l.clear(); p(log)
a=b=[1,2,3]; a[1:2]=a; p(a,b); a[:]=[]; p(b); t=[1,2]; s=t[:]; t[0:0]=t; p(t,s)
part('finalizers')
it=iter(l:=[1,2,3]); next(it); l[:]=[9,8,7,6]; p(list(it)); l.append(1); p(list(it))
for mk in (list, tuple, str, range, bytes):
    x=mk('abc\u00e9d\0e') if mk is str else mk(range(5)) if mk is not range else range(5)
    i=iter(x); p(next(i)); j=i; p(list(j), list(i), next(i,None))
    i=iter(x); next(i); import copy; c=copy.copy(i); p(list(i), list(c)); 
    try: p(i.__length_hint__())
    except AttributeError as e: p(str(e))
p(list(range(2**31-2,2**31+3)), list(range(-2**31+2,-2**31-3,-1)), list(range(2**70,2**70+3)))
i=iter(range(2**31-2,2**31+3)); p([next(i) for _ in range(5)], next(i,'end'), next(i,'end'))
l=[]; i=iter(l); p(next(i,0)); l.append(1); p(next(i,0))
l=[1,2,3]
for x in l:
    if x<3 and len(l)<8: l.append(x*10)
p(l)
part('iterators')
h1=[]
for _ in range(500):
    r=random.random()
    if r<.6 or not h1: heapq.heappush(h1,random.choice([random.random(),random.randrange(50)]))
    elif r<.8: p(heapq.heappop(h1))
    elif r<.9: p(heapq.heapreplace(h1,3))
    else: p(heapq.heappushpop(h1,2.5))
p(h1); q=['b','a',('x',)][:2]; heapq.heapify(q); p(heapq.heappop(q)); nan=float('nan'); q=[nan,1.0,0.5]; heapq.heapify(q); p([str(heapq.heappop(q)) for _ in range(3)])
try: heapq.heappush([1],'a')
except TypeError as e: p(str(e))
part('heapq')
o=collections.OrderedDict((i,i) for i in range(20))
for i in (3,5,19,0): o.move_to_end(i); o.move_to_end((i+1)%20,last=False)
p(o, o.popitem(), o.popitem(last=False), o)
part('ordered dict')
for x in ('abc','\u00e9\u20ac\U0001f600'*9,'a'*7+'\u00e9'+'b'*20,'x'*33,''):
    for e in ('utf-16','utf-16-le','utf-16-be','utf-32','utf-32-be','utf-32-le'):
        b=x.encode(e); p(b); assert b.decode(e)==x
    p(x.upper(),x.lower())
for b in (b'a\0'*9+b'\0\xd8', b'a\0'*9+b'\x80\0b\0'*5, b'a\0'*8+b'a', b'\0a'*9+b'\x80\0'):
    for e in ('utf-16-le','utf-16-be'):
        for er in ('strict','replace','ignore'):
            try: p(b.decode(e,er))
            except UnicodeDecodeError as x: p(str(x))
part('utf-16')
D_=[Decimal(random.choice([-1,1])*random.randrange(10**random.randrange(1,45))).scaleb(random.randrange(-40,40)) for _ in range(120)]+[Decimal(0),Decimal('0E-10'),Decimal(1)]
for prec in (1,5,28,60):
    for rnd in (ROUND_HALF_EVEN,ROUND_UP,ROUND_FLOOR,ROUND_05UP):
        c=getcontext(); c.prec=prec; c.rounding=rnd; c.clear_flags()
        for a in D_:
            b=random.choice(D_); p(a+b,a-b,a*b, a/b if b else 0, +a, sorted(str(k) for k,v in c.flags.items() if v))
def g():
    with localcontext() as c: c.prec=3; yield Decimal(1)/3; yield Decimal(2)/3
getcontext().prec=9; x=g(); p(next(x),Decimal(1)/3,next(x)); 
part('decimal')
# for a class, `hash(E)==id(E)>>4` holds in CPython and never here (README, differences): what is looked at is that neither changes
class E: pass
class F(E):
    def __eq__(s,o): return isinstance(o,F)
    def __hash__(s): return 5
class G(float): pass
es=[E() for _ in range(50)]; d={e:i for i,e in enumerate(es)}; p([d[e] for e in es], len({F(),F()}), {E:1,F:2}[F], hash(es[0])==id(es[0])>>4, (hash(E),id(E))==(object.__hash__(E),id(type(es[0]))), hash(G(2.5)), {G(1.0):3}[1], object.__hash__(es[1])==hash(es[1]))
class HH(E):
    def __del__(s): pass
x=HH(); p(hash(x)==id(x)>>4, {x:1}[x])
try: hash([])
except TypeError as e: p(str(e))
class Q:
    __hash__=None
try: hash(Q())
except TypeError as e: p(str(e))
part('identity')
# keys whose hashes follow each other, or differ by a power of two only: quadratic with a poor table
N = 20000
d = dict.fromkeys(range(N))
for i in range(N): d[(1 << 20) + i] = 1
for i in range(N): del d[i]; d[i] = 1
print(len(d), sum(d.get((1 << 21) + i, 0) for i in range(N)), list(d)[:3], list(d)[-3:])
d = {}
for x in range(150):
    for y in range(150): d[x << 20 | y] = 1
for i in range(N): d[i / 1024] = 2
print(len(d), sum(d.values()))

