# The 64 programs of the measure of speed: speed.py and compare.py run this file and read what it prints, the name of each program with the numbers
# of two processes, one that did nothing and one that ran it. Do not change a program: its figures could no longer be compared with the former ones.
import time,sys,io,gc
sys.setrecursionlimit(5000)
R={}
import os
def T(n,f,k=1):
    # each program starts from the same state, just after a collection: the collections counted are those that it causes itself
    f(); gc.collect(); r=[]
    for g in (lambda: None), f:
        sys.stdout.flush(); sys.stderr.flush()
        p=os.fork()
        if not p:
            g(); os._exit(0)
        os.waitpid(p,0); r.append(p)
    print(n,*r,flush=True)
import json,pickle,tokenize,ast,copy,textwrap,re,collections,struct,decimal,random,string,dataclasses,csv,heapq,bisect,itertools,functools,datetime,enum,inspect,difflib,argparse,base64,hashlib
import _pyio
src=open(inspect.__file__).read()[:60000]; src=src[:src.rindex('\ndef ')]+'\n'
data=[{'a':i,'b':[1,2.5,None,True],'c':'x'*10,'d':{'k':str(i)}} for i in range(500)]
js=json.dumps(data); pk=pickle.dumps(data)
want=sys.argv[1:]
def B(n,f,k=1):
    if not want or n in want: T(n,f,k)
B('json.dumps',lambda:json.dumps(data)); B('json.loads',lambda:json.loads(js)); B('json.indent',lambda:json.dumps(data[:100],indent=1))
B('pickle.dumps',lambda:pickle.dumps(data)); B('pickle.loads',lambda:pickle.loads(pk));
B('pickle._dumps',lambda:pickle._dumps(data[:50])); B('pickle._loads',lambda:pickle._loads(pickle.dumps(data[:50])))
B('tokenize',lambda:list(tokenize.generate_tokens(io.StringIO(src).readline))); B('ast.parse',lambda:ast.parse(src)); t=ast.parse(src)
B('ast.dump',lambda:ast.dump(t)); B('ast.unparse',lambda:ast.unparse(t)); B('ast.walk',lambda:sum(1 for _ in ast.walk(t))); B('compile',lambda:compile(src,'x','exec'))
B('deepcopy',lambda:copy.deepcopy(data[:100])); B('re.sub',lambda:re.sub(r'(\w+)\s*=\s*(\w+)',r'\2=\1',src)); B('re.findall',lambda:re.findall(r'\bdef (\w+)\(',src)); B('re.compile',lambda:(re.purge(),re.compile(r'(?P<a>\w+)(?:x|y)*[a-z0-9_]+?\s{2,3}$')))
big=[[i,{}] for i in range(100000)]
B('gc.collect',gc.collect); del big; gc.collect()
B('gc.small',gc.collect)
B('textwrap',lambda:textwrap.fill(src[:20000],70)); B('counter',lambda:collections.Counter(src)); B('split.join',lambda:' '.join(src.split())); B('replace',lambda:src.replace('self','me').upper().lower())
B('struct',lambda:[struct.unpack('<IhB',struct.pack('<IhB',i,3,4)) for i in range(1000)])
D=decimal.Decimal; B('decimal',lambda:sum((D(i)/D(7) for i in range(500)),D(0)))
B('bigint',lambda:pow(3,20000)%(10**50+7)); B('str(bigint)',lambda:str(3**8000)); B('int(str)',lambda:int('7'*4000))
rnd=random.Random(1); xs=[rnd.random() for _ in range(20000)]; B('random',lambda:[rnd.random() for _ in range(5000)]); B('sort',lambda:sorted(xs)); B('sort.key',lambda:sorted(xs[:5000],key=lambda x:-x)); B('shuffle',lambda:rnd.shuffle(xs[:2000]))
B('heapq',lambda:[heapq.heappop(h) for h in [heapq.nsmallest(1000,xs[:3000])] for _ in range(500)]); B('set',lambda:len({i%977 for i in range(5000)}|set(range(5000))))
B('dataclass',lambda:dataclasses.make_dataclass('A',['x','y'])); B('namedtuple',lambda:collections.namedtuple('P','x y')); B('enum',lambda:enum.Enum('E','a b c d'))
B('class',lambda:type('A',(),{'f':1}),200); B('csv',lambda:list(csv.reader(io.StringIO('a,b,"c d",1\n'*2000)))); B('datetime',lambda:[datetime.datetime(2020,1,1)+datetime.timedelta(days=i) for i in range(1000)]); B('strftime',lambda:[datetime.datetime(2020,1,1+i%28).strftime('%Y-%m-%d') for i in range(500)])
B('difflib',lambda:list(difflib.unified_diff(src.split('\n')[:200],src.split('\n')[5:210]))); B('fstring',lambda:[f'{i:>10}|{i!r}|{i/3:.2f}' for i in range(2000)]); B('percent',lambda:['%5d %s %.2f'%(i,i,i/3) for i in range(2000)]); B('format',lambda:['{:>5} {}'.format(i,i) for i in range(2000)])
B('bytes',lambda:bytes(bytearray(range(256))*100).translate(bytes(range(256)))); B('base64',lambda:base64.b64encode(src.encode())); B('sha256',lambda:hashlib.sha256(src.encode()*10)); B('encode',lambda:src.encode('utf-16').decode('utf-16')); B('lines',lambda:[l for l in io.StringIO(src)]); B('readlines',lambda:open(inspect.__file__).readlines()); B('open.iter',lambda:sum(len(l) for l in open(inspect.__file__)))
B('chain',lambda:sum(itertools.chain.from_iterable([range(10)]*1000))); B('product',lambda:sum(1 for _ in itertools.product(range(20),repeat=3))); B('groupby',lambda:[len(list(g)) for k,g in itertools.groupby(sorted(src[:5000]))]); B('lru',lambda:[functools.lru_cache(None)(lambda x:x)(i%10) for i in range(500)])
def mat(n=30):
    a=[[i*j for j in range(n)] for i in range(n)]; return [[sum(a[i][k]*a[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
B('matmul',mat);
def nq(n=6):
    def go(r,c,d,e): return 1 if r==n else sum(go(r+1,c|{i},d|{r+i},e|{r-i}) for i in range(n) if i not in c and r+i not in d and r-i not in e)
    return go(0,frozenset(),frozenset(),frozenset())
B('nqueens',nq); B('str+=',lambda:functools.reduce(lambda a,b:a+b,['ab']*3000)); B('slice',lambda:[xs[i:i+10] for i in range(3000)]); B('listdel',lambda:[xs2.pop(0) for xs2 in [xs[:3000]] for _ in range(3000)]); B('dictiter',lambda:[(k,v) for d in data for k,v in d.items()]); B('inspect',lambda:inspect.signature(argparse.ArgumentParser.__init__)); B('exec',lambda:exec('def f(x):\n  return x+1\nf(1)\n'),50)
