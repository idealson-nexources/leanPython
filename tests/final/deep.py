"""Functions written in Lean on a large input, each in a thread (small stack) and in a process of its own: which one ends the interpreter?   deep.py PYTHON
A recursion that is no loop once compiled overflows there. CPython says only: 136 operations."""
import subprocess, sys, concurrent.futures as cf
N = 1_000_000
OPS = """
b.hex()|b=os.urandom(N)
bytes.fromhex(h)|h=os.urandom(N).hex()
base64.b64encode(b)|b=os.urandom(N);import base64
base64.b64decode(b)|import base64;b=base64.b64encode(os.urandom(N))
base64.b85encode(b)|b=os.urandom(N//4);import base64
binascii.b2a_qp(b)|b=os.urandom(N);import binascii
binascii.a2b_qp(b)|import binascii;b=binascii.b2a_qp(os.urandom(N))
binascii.crc32(b)|b=os.urandom(N);import binascii
zlib.adler32(b)|b=os.urandom(N);import zlib
hashlib.md5(b).digest()|b=os.urandom(N);import hashlib
hashlib.sha256(b).digest()|b=os.urandom(N);import hashlib
hashlib.sha3_256(b).digest()|b=os.urandom(N);import hashlib
hashlib.blake2b(b).digest()|b=os.urandom(N);import hashlib
hashlib.sha1(b).digest()|b=os.urandom(N);import hashlib
json.dumps(l)|import json;l=list(range(N))
json.loads(s)|import json;s=json.dumps(list(range(N)))
json.dumps(l)|import json;l='é"\\\\\\n'*N
json.loads(s)|import json;s=json.dumps('é"\\\\\\n'*N)
json.dumps(l,indent=1)|import json;l={str(i):[i] for i in range(N//5)}
pickle.dumps(l)|import pickle;l=[str(i) for i in range(N)]
pickle.loads(s)|import pickle;s=pickle.dumps([str(i) for i in range(N)])
pickle.loads(s)|import pickle;s=pickle.dumps([(i,) for i in range(N)],0)
marshal.loads(marshal.dumps(l))|import marshal;l=[str(i) for i in range(N)]
re.findall(r'\\w+',s)|import re;s='ab cd '*N
re.sub(r'(a)(b)?',r'\\2\\1',s)|import re;s='ab cd '*(N//5)
re.match(r'(?:a|b)*',s)|import re;s='ab'*N
re.match(r'(a|b)*?c',s)|import re;s='ab'*(N//5)+'c'
re.match(r'(?:.|\\n)*',s)|import re;s='ab\\n'*N
re.split(r'[,;]',s)|import re;s='a,b;'*N
re.fullmatch(r'(?:(a)|b)*',s)|import re;s='ab'*(N//5)
s.split()|s='ab  cd é'*N
s.split(',')|s='a,b'*N
s.splitlines()|s='a\\nb\\r\\n'*N
s.replace('a','bc')|s='ab'*N
s.upper().lower().title().swapcase().casefold()|s='aéßB '*N
s.translate(t)|s='aéßB '*N;t={97:'xx',233:None}
s.encode('utf-8').decode('utf-8')|s='aé€𝄞'*N
s.encode('utf-16').decode('utf-16')|s='aé€𝄞'*N
s.encode('utf-7').decode('utf-7')|s='aé€𝄞'*(N//10)
s.encode('cp1252').decode('cp1252')|s='aé€'*N
s.encode('ascii','xmlcharrefreplace')|s='aé€'*N
s.encode('ascii','backslashreplace').decode('unicode_escape')|s='aé€'*N
s.encode('shift_jis').decode('shift_jis')|s='aあ'*N
s.encode('gb18030').decode('gb18030')|s='aあé'*N
s.encode('iso2022_jp').decode('iso2022_jp')|s='aあ'*N
s.encode('punycode').decode('punycode')|s='aé'*2000
b.decode('utf-8','replace')|b=os.urandom(N)
b.decode('latin-1')|b=os.urandom(N)
repr(b)|b=os.urandom(N)
repr(s)|s='aé\\n\\x01'*N
ast.literal_eval(s)|import ast;s=repr(['é\\n']*(N//20))
s.strip('ab')|s='ab'*N+'c'+'ba'*N
s.expandtabs()|s='a\\tb\\n'*N
s.zfill(3*N).center(4*N)|s='ab'*N
s.isalnum(),s.isidentifier(),s.isprintable()|s='ab'*N
s.find('abc'),s.count('ab'),s.rfind('ba c')|s='ab'*N
s%tuple(l)|s='%d,'*N;l=range(N)
s.format(*l)|s='{},'*N;l=range(N)
''.join(l)|l=['a','é']*N
unicodedata.normalize('NFKD',s)|import unicodedata;s='éﬁ각'*N
unicodedata.normalize('NFC',s)|import unicodedata;s='e\\u0301\\u0300'*N
unicodedata.normalize('NFC',s)|import unicodedata;s='e'+'\\u0301\\u0327'*(N//50)
sorted(l)|import random;l=[random.random() for i in range(N)]
sorted(l)|l=list(range(N))[::-1]
sorted(l,key=str)|l=list(range(N))
l.reverse(),l.index(N-1),l.count(3),l*2,l==l[:]|l=list(range(N))
l.remove(N-1)|l=list(range(N))
min(l),max(l),sum(l)|l=list(range(N))
sum(l),math.fsum(l)|import math;l=[i/7 for i in range(N)]
str(n)|n=(1<<N//4)-1;sys.set_int_max_str_digits(0)
int(s)|s='7'*(N//10);sys.set_int_max_str_digits(0)
pow(3,n,m)|n=(1<<2000)-1;m=(1<<2000)-5
n*n//7,n>>5,n&(n>>3),n.bit_count()|n=(1<<N*8)-1
n.to_bytes(N,'little'),int.from_bytes(bytes(N)+b'1','big')|n=(1<<N*8)-1
math.factorial(20000)|import math
math.comb(20000,10000)|import math
math.gcd(a,b),math.isqrt(a)|import math;a=3**20000;b=7**15000
Decimal(s)+Decimal(s)*2|from decimal import *;s='7'*(N//10);getcontext().prec=N//10
str(Decimal(s)/3)|from decimal import *;s='7'*(N//50);getcontext().prec=N//50
set(l)|set(m),set(l)&set(m),set(l)-set(m),frozenset(l)|l=range(N);m=range(N//2,2*N)
dict.fromkeys(l)|l=range(N)
{**d},d==dict(d),list(d.items())|d={i:i for i in range(N)}
hash(t),t==tuple(l),t+t,t*2|l=list(range(N));t=tuple(l)
list(itertools.accumulate(l)),list(itertools.chain.from_iterable([[i] for i in l]))|import itertools;l=range(N)
list(itertools.dropwhile(lambda x:x<N-1,l)),list(itertools.compress(l,l)),list(itertools.filterfalse(None,[0]*N+[1]))|import itertools;l=range(N)
list(itertools.combinations(range(100),3)),list(itertools.permutations(range(60),3)),list(itertools.product(range(100),repeat=3))|import itertools
next(filter(None,l))|l=[0]*N+[1]
any(l),all(l)|l=[0]*N+[1]
list(zip(l,l)),list(map(str,l)),list(enumerate(l)),list(reversed(l))|l=list(range(N))
collections.Counter(s),collections.deque(s,10)|import collections;s='ab'*N
collections.deque(l).index(N-1)|import collections;l=range(N)
heapq.nsmallest(5,l),heapq.heapify(l),list(heapq.merge(l,l))|import heapq;l=list(range(N))[::-1]
bisect.bisect(l,5)|import bisect;l=list(range(N))
array.array('i',l).tobytes()|import array;l=range(N)
array.array('d',l).byteswap()|import array;l=range(N)
struct.pack('%di'%N,*l),struct.unpack('%di'%N,bytes(4*N))|import struct;l=range(N)
memoryview(b).tolist(),memoryview(b)[::3].tobytes(),memoryview(b)==b|b=os.urandom(N)
bytearray(b).translate(bytes(range(256)),b'ab')|b=os.urandom(N)
b.split(b'a'),b.replace(b'a',b''),b.find(b'abcdefgh'),b.count(b'a'),b.strip(b'a')|b=os.urandom(N)
list(csv.reader(l))|import csv;l=['a,"b '+chr(34)*2+'c",d']*(N//3)
list(csv.reader([s]))|import csv;csv.field_size_limit(9*N);s='"'+'a'*N+'",'+'b,'*N
csv.writer(io.StringIO()).writerows(l)|import csv,io;l=[('a,b',1,'"')]*(N//3)
io.StringIO(s).readlines(),io.StringIO(s).read()|import io;s='ab\\r\\n'*N
io.TextIOWrapper(io.BytesIO(s),encoding='utf-8').readlines()|import io;s='aé\\r\\n'.encode()*N
io.BufferedReader(io.BytesIO(b)).readline()|import io;b=b'a'*N*5
compile(s,'f','exec')|s='x=1\\n'*(N//20)
compile(s,'f','exec')|s='x=['+'1,'*(N//5)+']'
compile(s,'f','exec')|s='x='+'+'.join(['1']*2000)
compile(s,'f','exec')|s='x="'+'a'*N+'"'
compile(s,'f','exec')|s='#'+'a'*N+'\\n'+'\\n'*N
compile(s,'f','exec')|s='if a: pass\\n'+'elif b: pass\\n'*900
exec(s,{})|s='x=1\\n'*(N//20)
ast.unparse(ast.parse(s))|import ast;s='x=1\\n'*(N//20)
list(tokenize.generate_tokens(io.StringIO(s).readline))|import io,tokenize;s='x = (1, "a")\\n'*(N//50)
xml.etree.ElementTree.fromstring(s)|import xml.etree.ElementTree;s='<a>'+'<b c="d">e&amp;</b>'*(N//10)+'</a>'
xml.etree.ElementTree.fromstring(s)|import xml.etree.ElementTree;s='<a b="'+'c'*N+'">'+'d'*N+'<!--'+'e'*N+'--></a>'
xml.etree.ElementTree.tostring(x_)|import xml.etree.ElementTree;x_=xml.etree.ElementTree.fromstring('<a>'+'<b c="d">e&amp;</b>'*(N//10)+'</a>')
html.unescape(s),html.escape(s)|import html;s='&lt;a&#233;'*(N//5)
lzma.decompress(z)|import lzma;z=lzma.compress(os.urandom(N))
lzma.compress(b,preset=9)|import lzma;b=os.urandom(N//2)+b'abc'*N
bz2.decompress(z)|import bz2;z=bz2.compress(os.urandom(N))
bz2.compress(b)|import bz2;b=(b'ab'*N)
gzip.compress(b)|import gzip;b=os.urandom(N)
zlib.decompress(z)|import zlib;z=zlib.compress(os.urandom(N),0)
random.Random(1).getrandbits(N*8),random.Random(1).randbytes(N),random.shuffle(l)|import random;l=list(range(N))
statistics.fmean(l),statistics.linear_regression(l,l)|import statistics;l=list(range(N//10))
datetime.datetime.now().strftime('%Y'*20000)|import datetime
fnmatch.filter(l,'*a*')|import fnmatch;l=['bab']*N
textwrap.wrap(s)|import textwrap;s='abc '*(N//20)
difflib.SequenceMatcher(None,s,s).ratio()|import difflib;s=[str(i) for i in range(N//20)]
sqlite3.connect(':memory:').execute('select length(?)',(s,)).fetchone()|import sqlite3;s='a'*N
range(N)==range(N),N-1 in range(N),range(0,N,3).index(N//3*3-3)|pass
f'{s:>{3*N}}',s[::-1],s[::2],s*3,s==s[:],s<s+'a'|s='aé'*N
l.__setitem__(slice(None,None,2),[0]*N)|l=[1]*(2*N)
l.__delitem__(slice(None,None,2))|l=[1]*(2*N)
del_(l)|del_=lambda l:l.clear();l=[[] for i in range(N)]
""".strip("\n").split("\n")


def one(line):
    op, setup = line.rsplit("|", 1)
    code = f"import os,sys,threading\nN={N}\n{setup}\ne=[]\ndef f():\n  try: {op}\n  except BaseException as x: e.append(x)\nthread_=threading.Thread(target=f); thread_.start(); thread_.join()\nif e: print(type(e[0]).__name__, str(e[0])[:80])"
    try: p = subprocess.run([sys.argv[1], "-c", code], capture_output=True, text=True, timeout=240)
    except subprocess.TimeoutExpired: return "too slow", op, setup
    return p.returncode or p.stdout.strip() and "error", op, setup, p.stdout.strip(), p.stderr.strip()[-150:]


with cf.ThreadPoolExecutor(2) as pool:
    for r in pool.map(one, OPS):
        if r[0]: print(*r, sep=" | ", flush=True)
print(len(OPS), "operations")
