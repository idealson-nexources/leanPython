#!/usr/bin/env python3
"""Loops of small operations on a container of n elements, at n and at 4 n: which ones grow faster than with CPython?

    growth.py CPYTHON LEANPYTHON [WORD ...]

An operation that copies or searches the whole container each time shows here (about 16 times the time for 4 times the elements). Printed: growth above 8 where
CPython's stays below 6."""
import subprocess, sys

OPS = """
d.popitem() ## d=dict.fromkeys(range(n))
d.pop(i) ## d=dict.fromkeys(range(n))
d.pop(next(iter(d))) ## d=dict.fromkeys(range(n))
d.pop(n-1-i) ## d=dict.fromkeys(range(n))
del d[i]; d[i]=1 ## d=dict.fromkeys(range(n))
d.setdefault(-i) ## d=dict.fromkeys(range(n))
d.update({-i:1}) ## d=dict.fromkeys(range(n))
next(iter(d)); next(reversed(d)) ## d=dict.fromkeys(range(n))
d[str(i)]=1; del d[str(i)] ## d={str(-i):i for i in range(1,n)}
d.popitem() ## import collections;d=collections.OrderedDict.fromkeys(range(n))
d.popitem(False) ## import collections;d=collections.OrderedDict.fromkeys(range(n))
d.move_to_end(i) ## import collections;d=collections.OrderedDict.fromkeys(range(n))
d.move_to_end(i,False) ## import collections;d=collections.OrderedDict.fromkeys(range(n))
s.pop() ## s=set(range(n))
s.discard(i); s.add(i) ## s=set(range(n))
s.pop(); s.add(-i) ## s=set(range(n))
s|={i} ## s=set(range(n))
s-={i} ## s=set(range(n))
s.difference_update((i,)) ## s=set(range(n))
next(iter(s)) ## s=set(range(n))
l.pop() ## l=list(range(n))
l.append(i); l.pop() ## l=list(range(n))
l[i]=l[-i] ## l=list(range(n))
l+=[i] ## l=[]
l.extend((i,)) ## l=list(range(n))
l[-1:]=[] ## l=list(range(n))
del l[-1] ## l=list(range(n))
l[i:i+2]=[1,2] ## l=list(range(n))
l[i:i+2] ## l=list(range(n))
m=l; m.append(1) ## l=list(range(n))
q.append(i); q.popleft() ## import collections;q=collections.deque(range(n))
q.appendleft(i); q.pop() ## import collections;q=collections.deque(range(n))
q.rotate(1) ## import collections;q=collections.deque(range(n))
q[0]; q[-1]; q[-1]=1 ## import collections;q=collections.deque(range(n))
q.append(i) ## import collections;q=collections.deque(range(n),n)
b.append(1) ## b=bytearray(n)
b+=b'a' ## b=bytearray(n)
b[i]=1; b.pop() ## b=bytearray(2*n)
del b[:1] ## b=bytearray(n)
b[i:i+2]=b'ab' ## b=bytearray(n)
b[-1:]=b'' ## b=bytearray(n)
b.extend(b'ab') ## b=bytearray(n)
a.append(1) ## import array;a=array.array('i',range(n))
a[i]=1; a.pop() ## import array;a=array.array('i',range(2*n))
a.extend(a[:1]) ## import array;a=array.array('i',range(n))
m[i]=1; m[i:i+2]=b'ab' ## m=memoryview(bytearray(2*n))
m[i:]; m[i:i+3].tobytes() ## m=memoryview(bytearray(2*n))
f.write(b'a') ## import io;f=io.BytesIO()
f.write(b'a'); f.seek(0,2) ## import io;f=io.BytesIO(bytes(n))
f.read(1) ## import io;f=io.BytesIO(bytes(n))
f.seek(i); f.write(b'x') ## import io;f=io.BytesIO(bytes(n))
f.readline() ## import io;f=io.BytesIO(b'a\\n'*n)
f.write('a') ## import io;f=io.StringIO()
f.write('\\u00e9') ## import io;f=io.StringIO()
f.read(1) ## import io;f=io.StringIO('a'*n)
f.read(1) ## import io;f=io.StringIO('\\u00e9'*n)
f.readline() ## import io;f=io.StringIO('a\\n'*n)
f.read(1) ## import io;f=io.TextIOWrapper(io.BytesIO(b'a'*n))
f.readline() ## import io;f=io.TextIOWrapper(io.BytesIO(b'a\\n'*n))
f.tell() ## import io;f=io.StringIO('a'*n)
s[i] ## s='a'*n
s[i] ## s='\\u00e9'*n
s[i]; s[-i-1] ## s='\\U0001f600a'*n
s[i:i+3] ## s='\\u00e9'*n
s.startswith('a',i) ## s='\\u00e9'*n
s.find('\\u00e9',i) ## s='\\u00e9'*n
len(s) ## s='\\u00e9'*n
s+='a' ## s=''
s+='\\u00e9' ## s=''
b[i]; b[i:i+3] ## b=bytes(n)
p.match(s,i) ## import re;s='ab '*n;p=re.compile('[a-z]*')
p.match(s,i) ## import re;s='\\u00e9b '*n;p=re.compile('[a-z]*')
p.match(b,i) ## import re;b=b'ab '*n;p=re.compile(b'[a-z]*')
p.search(s,i).start() ## import re;s='\\u00e9b '*n;p=re.compile('b')
next(p) ## import re;p=re.finditer('a','\\u00e9a'*n)
j.raw_decode(s,2*i) ## import json;s='1 '*n;j=json.JSONDecoder()
heapq.heappush(h,-i) ## import heapq;h=[]
heapq.heappop(h) ## import heapq;h=list(range(n))
heapq.heapreplace(h,i) ## import heapq;h=list(range(n))
bisect.insort(l,n) ## import bisect;l=list(range(n))
bisect.bisect(l,i) ## import bisect;l=list(range(n))
setattr(o,str(i),1) ## class K: pass@o=K()
setattr(K,str(i),1) ## class K: pass
setattr(K,'a',i); K.a ## class K: pass@for i in range(n): setattr(K,str(i),1)
delattr(o,str(i)) ## class K: pass@o=K()@for i in range(n): setattr(o,str(i),1)
globals()['g']=i ## for i in range(n): globals()[str(i)]=1
w.add(o[i]) ## import weakref@class K: pass@o=[K() for i in range(n)];w=weakref.WeakSet()
w[i]=o[i] ## import weakref@class K: pass@o=[K() for i in range(n)];w=weakref.WeakValueDictionary()
w[o[i]]=1; del w[o[i]] ## import weakref@class K: pass@o=[K() for i in range(n)];w=weakref.WeakKeyDictionary()
r.append(weakref.ref(o)) ## import weakref@class K: pass@o=K();r=[]
r.append(weakref.ref(o,f)) ## import weakref@class K: pass@def f(x): pass@o=K();r=[]
r.pop() ## import weakref@class K: pass@def f(x): pass@o=K();r=[weakref.ref(o,f) for i in range(n)]
r.append(type('A',(K,),{})) ## class K: pass@r=[]
c(i) ## import functools@c=functools.lru_cache(n)(lambda x:x)
c(i) ## import functools@c=functools.lru_cache(n//2)(lambda x:x)@for i in range(n): c(-i)
c[i%7]+=1 ## import collections;c=collections.Counter(range(n))
c.appendleft(i) ## import collections;c=collections.deque(maxlen=n//2)
next(x) ## x=itertools.chain.from_iterable([[1]]*n)
next(x); y=copy.copy(x) ## x=iter(list(range(n)))
next(x) ## x=iter(list(range(n)))
next(x) ## x=reversed(list(range(n)))
next(x) ## x=iter({i:i for i in range(n)}.items())
next(x) ## x=reversed({i:i for i in range(n)})
next(x) ## x=iter(set(range(n)))
next(x) ## x=iter('\\u00e9'*n)
next(x) ## x=itertools.islice(range(n),0,None)
next(x) ## x=itertools.groupby(range(n))
next(y); next(x) ## x,y=itertools.tee(range(n))
next(y) ## x,y=itertools.tee(range(n))
next(x) ## x=itertools.cycle(range(n))
next(x) ## x=itertools.combinations(range(900),2)
c.feed(b'a') ## import codecs;c=type('X',(),{'d':codecs.getincrementaldecoder('utf-8')(),'feed':lambda s,b:s.d.decode(b)})()
h.update(b'a') ## import hashlib;h=hashlib.sha256(bytes(n))
c.compress(b'a') ## import zlib;c=zlib.compressobj()
c.decompress(z[i:i+1]) ## import zlib;z=zlib.compress(os.urandom(n));c=zlib.decompressobj()
c.decompress(z,1) if not i else c.decompress(c.unconsumed_tail,1) ## import zlib;z=zlib.compress(bytes(n));c=zlib.decompressobj()
c.compress(b'a') ## import bz2;c=bz2.BZ2Compressor()
c.compress(b'a') ## import lzma;c=lzma.LZMACompressor()
c.decompress(z[i:i+1]) ## import bz2;z=bz2.compress(os.urandom(n))+bytes(n);c=bz2.BZ2Decompressor()
c.decompress(z[i:i+1]) ## import lzma;z=lzma.compress(os.urandom(n));c=lzma.LZMADecompressor()
e.append(ET.Element('a')) ## import xml.etree.ElementTree as ET;e=ET.Element('a')
e[i]; e[-1] ## import xml.etree.ElementTree as ET;e=ET.Element('a');e.extend([ET.Element('a')]*n)
p.Parse('<b/>') ## import xml.parsers.expat as x;p=x.ParserCreate();p.Parse('<a>')
p.Parse('b') ## import xml.parsers.expat as x;p=x.ParserCreate();p.Parse('<a>')
p.Parse('b') ## import xml.parsers.expat as x;p=x.ParserCreate();p.Parse('<a><!--')
w.writerow([1,'a']) ## import csv,io;w=csv.writer(io.StringIO())
p.dump(i) ## import pickle,io;p=pickle.Pickler(io.BytesIO())
p.dump([i]) ## import pickle,io;p=pickle.Pickler(io.BytesIO());p.dump([[] for i in range(n)])
p.load() ## import pickle,io;p=pickle.Unpickler(io.BytesIO(pickle.dumps(1)*n))
marshal.load(f) ## import marshal,io;f=io.BytesIO(marshal.dumps(1)*n)
struct.unpack_from('i',b,i) ## import struct;b=bytes(n+9)
struct.pack_into('i',b,i,1) ## import struct;b=bytearray(n+9)
m[i]=1; m[i:i+2]; m.find(b'a',i,i+3) ## import mmap;m=mmap.mmap(-1,n)
x.execute('insert into t values(?)',(i,)) ## import sqlite3;x=sqlite3.connect(':memory:');x.execute('create table t(a)')
r.random(); r.getstate() if i%1000==0 else 0 ## import random;r=random.Random(1)
r.choice(l) ## import random;r=random.Random(1);l=list(range(n))
ev.call_soon(id) ## import asyncio;ev=asyncio.new_event_loop()
ev.call_later(9,id).cancel() ## import asyncio;ev=asyncio.new_event_loop()
c.run(v.set,i) ## import contextvars;v=contextvars.ContextVar('v');c=contextvars.copy_context()
v.set(i); contextvars.copy_context() ## import contextvars;v=contextvars.ContextVar('v');[contextvars.ContextVar('v').set(1) for i in range(n)]
sys.intern('x%d'%i) ## pass
r.append(lambda: i) ## r=[]
r.append(ValueError(i)) ## r=[]
r.append([r]) ## r=[]
o.f() ## class K:@  def f(self): pass@o=K();r=[K() for i in range(n)]
x=(x,) ## x=()
x=[x] ## x=[]
l.insert(0,i) ## l=list(range(n))
l.pop(0) ## l=list(range(n))
l.insert(i,i); l.remove(i) ## l=[]
heapq.heappushpop(h,i) ## import heapq;h=list(range(n))
s.pop(); len(s) ## s=set(map(str,range(n)))
q[i]; q[len(q)//2] ## import collections;q=collections.deque(range(9))@q.extend(range(n))
q.insert(1,i) ## import collections;q=collections.deque(range(9))
a[i:i+3]; a[-1] ## import array;a=array.array('i',range(n))
a.pop() ## import array;a=array.array('d',range(n))
m[i:i+4].cast('B') ## m=memoryview(bytearray(n+9))
f.getvalue()[:1] if i%1000==0 else f.write(b'ab') ## import io;f=io.BytesIO()
f.getbuffer()[i:i+1] ## import io;f=io.BytesIO(bytes(n))
o.s+='a' ## class K: s=''@o=K()
d['a']+='a' ## d={'a':''}
l[0]+='a' ## l=['']
s=s+'a'+'b' ## s=''
s='%s%s'%(s[-5:],'a') ## s=''
next(p).group() ## import re;p=re.finditer('.','\u00e9a'*n)
p.sub('',s[:9]); p.match(s,i).end() ## import re;s='\u00e9'*n;p=re.compile('\\w?')
next(r) ## import csv;r=csv.reader(['a,b']*n)
next(r) ## import csv,io;r=csv.reader(io.StringIO('\u00e9,b\\n'*n))
c.fetchone() ## import sqlite3;c=sqlite3.connect(':memory:').execute('with recursive c(x) as (select 1 union all select x+1 from c) select x from c')
j.scan_once('[1]',0); next(it) ## import json;j=json.JSONDecoder();it=json.JSONEncoder().iterencode(range(0) or list(range(2*n)))
log.info('a') ## import logging,io;log=logging.getLogger('x');log.setLevel(10);log.addHandler(logging.StreamHandler(io.StringIO()))
logging.getLogger('a%d.b'%i) ## import logging
r.append([i,[i]]) ## r=[[j] for j in range(n)]
r.append(K()) ## class K: pass@r=[]
r.append({i:[i]}) ## r=[]
t.feed('<a>b</a>') ## import html.parser;t=html.parser.HTMLParser()
q.put(i); q.get() ## import queue;q=queue.Queue()
q.put(i) ## import queue;q=queue.PriorityQueue()
s.enter(9,1,id) ## import sched;s=sched.scheduler()
c.maps[0][i]=1; c.new_child() ## import collections;c=collections.ChainMap({})
"""
lines = [l.replace("\\\\", "\\").split(" ## ") for l in OPS.strip().split("\n")]


def times(python, op, before):
    """Seconds at n and at 4 n, in one process each; n grows until the time says something."""
    code = "import os,sys,time,itertools,copy\ndef run(n):\n  exec(before,g:={**globals(),'n':n})\n  exec('def loop():\\n  global x,y,s,d,l,b\\n  for i in range(n): '+op,g)\n  t=time.perf_counter(); g['loop'](); return time.perf_counter()-t\n" \
        "n=1000\nwhile (a:=run(n))<0.02 and n<16000: n*=2\nprint(n,a,run(4*n)); sys.stdout.flush(); os._exit(0)"
    code = f"op={op!r}\nbefore={before.replace('@', chr(10))!r}\n" + code
    try: p = subprocess.run([python, "-c", code], capture_output=True, text=True, timeout=120)
    except subprocess.TimeoutExpired: return "too slow"
    return tuple(map(float, p.stdout.split())) if p.returncode == 0 and p.stdout else p.stderr.strip()[-120:]


ops = [o for o in lines if len(sys.argv) < 4 or any(w in " ## ".join(o) for w in sys.argv[3:])]; bad = 0
for op, before in ops:
    c, o = times(sys.argv[1], op, before), times(sys.argv[2], op, before)
    if isinstance(c, str) and isinstance(o, str) and c == o: print("wrong line:", op, "##", before, c, flush=True); continue
    if isinstance(c, str) or isinstance(o, str) or o[2] / o[1] > 8 and c[2] / c[1] < 6 or o[2] / o[0] > 60 * c[2] / c[0]:
        bad += 1; say = lambda x: x if isinstance(x, str) else f"n={x[0]:.0f}: {x[1]:.4f} s, 4 n: {x[2]:.4f} s"
        print(f"{op} ## {before}"[:160], f"    CPython  {say(c)}", f"    ours     {say(o)}", sep="\n", flush=True)
print(f"{len(ops)} loops, {bad} grow otherwise")
