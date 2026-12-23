# Random generators and coroutines, driven at random (next, send, throw, close, dropped at any point); shows what is seen of them.
#   generators_random.py                 the programs of SEEDS, in full
#   generators_random.py FROM TO [v]     a digest of each of these programs, or all of it with v
#   ... gc                               leave the collector on, and do not collect after each dropped generator
# The collector is off because it may come at any time: what it finishes would show in another program than its own.
import random,sys,hashlib,traceback,gc
# in the first ones CPython has a cycle (exception, traceback, frame) that only the collector undoes
SEEDS=[72,145,875,1028,1719,1854,2050,2148,2295,2468,2701,2724,2833, 341,998,1163,1475,1766,2430]
AUTO='gc' in sys.argv; ARGS=[a for a in sys.argv[1:] if a!='gc']; V=len(ARGS)!=2
if ARGS: SEEDS=range(int(ARGS[0]),int(ARGS[1]))
if not AUTO: gc.disable()
log=[]
def w(*a): log.append(repr(a))
class CM:
    def __init__(s,n,sup): s.n=n; s.sup=sup
    def __enter__(s): w('enter',s.n); return s.n
    def __exit__(s,t,v,tb): w('exit',s.n,t and t.__name__,str(v),tb and tb.tb_lineno); return s.sup
class D:
    def __init__(s,n): s.n=n
    def __del__(s): w('del',s.n)
class It:
    def __init__(s,n,bad): s.n=n; s.bad=bad; s.i=0
    def __iter__(s): return s
    def __next__(s):
        s.i+=1
        if s.i==s.bad: raise KeyError('it',s.n)
        if s.i>s.n: raise StopIteration
        return s.i
def sub(n):
    try:
        for i in range(n):
            r=yield ('s',i)
            if r=='x': return r
    except ValueError as e: w('sub',str(e)); yield 'caught'
    finally: w('subfin',n)
    return n*10
class Mk:
    def __init__(s,r,co): s.r=r; s.co=co; s.n=0
    def nm(s): s.n+=1; return s.n
    def ex(s):
        return s.r.choice(['x','y','x+1' if 0 else 'f(x)+1','(x,y)','len(str(x))','1','f(x)','[i for i in range(3)]','x if y else 0','D(%d)and 5'%s.nm()])
    def cond(s): return s.r.choice(['x','not y','f(x)%2','c()','c()<3','y==2','True'])
    def y(s):
        r=s.r
        if s.co: return r.choice(['x=await aw(%d)'%r.randrange(3),'await aw(1)','y=await co2(%d)'%r.randrange(3),'x=[await aw(1) for i in range(2)]'])
        return r.choice(['yield','yield x','y=yield x','yield (yield 1)','x=yield from sub(%d)'%r.randrange(3),'yield from [1,2]','z=(yield 7),2','f((yield y))','yield y if x else 3','yield from (i*2 for i in range(2))','yield D(%d)and 1'%s.nm(),
          'x=yield from It(2,%d)'%r.randrange(5)])
    def st(s,d,loop,ind):
        r=s.r; p='    '*ind; k=r.random()
        if d<=0 or k<.33: return [p+s.y()]
        if k<.45: return [p+r.choice(['x=%s'%s.ex(),'y=%s'%s.ex(),'w("a",str(x)[:9],str(y)[:9])','x,y=y,x','d=D(%d)'%s.nm(),'pass'])]
        if k<.50 and loop: return [p+'if c()>%d: %s'%(r.randrange(2,9),r.choice(['break','continue']))]
        if k<.53: return [p+'if c()>%d: return %s'%(r.randrange(3,12),s.ex() if not s.co else 'x')]
        if k<.57: return [p+'if c()>%d: raise %s'%(r.randrange(3,9),r.choice(['ValueError("v")','KeyError(1)','StopIteration(3)','GeneratorExit','IndexError from ValueError(1)']))]
        b=lambda l=loop:s.bl(d-1,l,ind+1)
        if k<.68:
            o=[p+'if %s:'%s.cond()]+b()
            if r.random()<.5: o+=[p+'else:']+b()
            return o
        if k<.80:
            o=[p+r.choice(['for i in range(%d):'%r.randrange(4),'for x in [3,4]:','for i,y in enumerate("ab"):','for i in It(3,%d):'%r.randrange(6),'for x in (j for j in range(2)):'])]+b(1)
            if r.random()<.3: o+=[p+'else:']+b()
            return o
        if k<.86:
            o=[p+'while c()%%%d:'%r.randrange(2,6)]+b(1)
            if r.random()<.3: o+=[p+'else:']+b()
            return o
        if k<.95:
            o=[p+'try:']+b(); q=r.random()
            if q<.7:
                for t in r.sample(['ValueError','KeyError','(IndexError,TypeError)','GeneratorExit','Exception as e','RuntimeError as e'],r.randrange(1,3)): o+=[p+'except %s:'%t]+b()+([p+'    raise'] if r.random()<.25 else [])
                if r.random()<.3: o+=[p+'else:']+b()
            if q>.5: o+=[p+'finally:']+[p+'    w("fin",%d)'%s.nm()]+(b() if r.random()<.5 else [])
            return o
        if k<.98: return [p+'with CM(%d,%s)%s:'%(s.nm(),r.random()<.3,r.choice(['',' as x']))]+b()
        return [p+'match x:',p+'    case 1|3:']+s.bl(d-1,loop,ind+2)+[p+'    case _:']+s.bl(d-1,loop,ind+2)
    def bl(s,d,loop,ind):
        o=[]
        for _ in range(s.r.randrange(1,4)): o+=s.st(d,loop,ind)
        return o
def look(g,co):
    p='cr' if co else 'gi'; f=getattr(g,p+'_frame'); q=getattr(g,'cr_await' if co else 'gi_yieldfrom')
    w(f and (f.f_lineno,f.f_lasti>=0,sorted((k,str(v)[:40]) for k,v in f.f_locals.items() if '<' not in str(v)),f.f_back is None),getattr(g,p+'_running'),getattr(g,p+'_suspended'),q is not None and type(q).__name__)
def tb(e):
    o=[]
    while e and len(o)<9: o.append((type(e).__name__,str(e)[:50] if '<' not in str(e) else '',[(x.name,x.lineno) for x in traceback.extract_tb(e.__traceback__) if x.name!='run'],e.__suppress_context__)); e=e.__cause__ or e.__context__
    return o
class Aw:
    def __init__(s,n): s.n=n
    def __await__(s):
        for i in range(s.n): v=yield ('aw',i); w('got',v)
        return s.n
def run(seed):
    r=random.Random(seed); co=r.random()<.2; m=Mk(r,co)
    src='%sdef gen(x,y):\n    d=None\n'%('async ' if co else '')+'\n'.join(m.bl(4,0,1))+'\n    %s\n'%m.y()
    cnt=[0]
    def c(): cnt[0]+=1; return cnt[0] if cnt[0]<200 else 0
    def f(v): return v if isinstance(v,int) else 1
    async def co2(n):
        for i in range(n): await Aw(1)
        return n
    g={'w':w,'CM':CM,'D':D,'It':It,'sub':sub,'c':c,'f':f,'aw':Aw,'co2':co2}
    try: exec(compile(src,'g%d'%seed,'exec'),g)
    except SyntaxError as e: w('syn',e.msg); return src
    for t in range(3):
        cnt[0]=0; it=g['gen'](r.randrange(3),r.randrange(3)); how=r.randrange(4)
        for j in range(r.randrange(1,25)):
            try:
                q=r.random()
                if q<.75 or how==0: v=it.send(None) if co else next(it)
                elif q<.88: v=it.send(r.choice([1,'x',None,0]))
                elif q<.95: v=it.throw(r.choice([ValueError('T'),KeyError(1),GeneratorExit(),StopIteration(4),IndexError]))
                else: it.close(); v='closed'
                w('v',v if '<' not in str(v) else type(v).__name__); v=None
            except BaseException as e: w('E',tb(e))
            if how: look(it,co)
        w('drop'); del it; AUTO or gc.collect(); w('dropped')
    return src
import warnings; warnings.simplefilter('ignore')
sys.unraisablehook=lambda u: w('unr',type(u.exc_value).__name__,str(u.exc_value)[:60] if '<' not in str(u.exc_value) else '',u.err_msg)
for s in SEEDS:
    log.clear(); src=run(s); t='\n'.join(log)
    if V: print('#',s); print(src); print(t)
    else: print(s,hashlib.md5(t.encode()).hexdigest()[:12],len(log))
