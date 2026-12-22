# Tables of the Unicode character database, from the reference interpreter.
import unicodedata as u,sys,collections
out=[]
def ranges(f,default):
    r=[];cur=None;start=0
    for c in range(0x110001):
        v=f(chr(c)) if c<0x110000 else None
        if v!=cur:
            if cur is not None and cur!=default: r.append((start,c-1,cur))
            cur=v;start=c
    return r
def sect(name,rs):
    out.append('@'+name); 
    prev=0;l=[]
    for a,b,v in rs:
        l.append(f"{a-prev:x}{'+%x'%(b-a) if b>a else ''}{':'+str(v) if v is not None else ''}"); prev=b
    out.append(' '.join(l))
sect('category',ranges(u.category,'Cn'))
sect('bidi',ranges(u.bidirectional,''))
sect('combining',ranges(lambda c:u.combining(c),0))
sect('mirrored',[(a,b,None) for a,b,v in ranges(u.mirrored,0)])
sect('width',ranges(u.east_asian_width,'N'))
def num(c):
    v=u.numeric(c,None)
    if v is None: return ''
    from fractions import Fraction
    f=Fraction(v).limit_denominator(1000)
    return str(f)
sect('decimal',[(a,b,v) for a,b,v in ranges(lambda c:u.decimal(c,-1),-1)])
sect('digit',ranges(lambda c:u.digit(c,-1),-1))
sect('numeric',ranges(num,''))
def dec(c):
    if 0xac00<=ord(c)<0xd7a4: return ''
    return u.decomposition(c).replace(' ',',')
sect('decomp',ranges(dec,''))
sect('idstart',[(a,b,None) for a,b,v in ranges(lambda c:c.isidentifier(),False)])
sect('idcont',[(a,b,None) for a,b,v in ranges(lambda c:('a'+c).isidentifier(),False)])
for n in 'isalpha isdecimal isdigit isnumeric islower isupper istitle isspace isprintable'.split():
    sect(n,[(a,b,None) for a,b,v in ranges(lambda c:getattr(c,n)(),False)])
# cased / case ignorable, through the final sigma rule
def cased(c): return ('A'+c+'\u03a3').lower() and ((c+'\u03a3').lower()[-1]=='\u03c2')
def ign(c): return ('A'+c+'\u03a3').lower()[-1]=='\u03c2' and not cased(c)
sect('cased',[(a,b,None) for a,b,v in ranges(cased,False)])
sect('ignorable',[(a,b,None) for a,b,v in ranges(ign,False)])
def m(fn):
    def g(c):
        r=getattr(c,fn)()
        if r==c: return ''
        if len(r)==1: return '%+d'%(ord(r)-ord(c))
        return ','.join('%x'%ord(x) for x in r)
    return g
for n in ('upper','lower','title','casefold'): sect(n,ranges(m(n),''))
# simple lower case (used by re)
import _sre
sect('sretolower',ranges(lambda c:(lambda d:'' if d==0 else '%+d'%d)(_sre.unicode_tolower(ord(c))-ord(c)),''))
o=u.ucd_3_2_0
def d32(f,g): return lambda c: '' if f(c)==g(c) else str(g(c)) or '-'
sect('category32',ranges(d32(u.category,o.category),''))
sect('bidi32',ranges(d32(u.bidirectional,o.bidirectional),''))
sect('width32',ranges(d32(u.east_asian_width,o.east_asian_width),''))
sect('mirrored32',ranges(d32(u.mirrored,o.mirrored),''))
sect('decimal32',ranges(d32(lambda c:u.decimal(c,-1),lambda c:o.decimal(c,-1)),''))
sect('numeric32',ranges(d32(lambda c:u.numeric(c,-1),lambda c:o.numeric(c,-1)),''))
sect('decomp32',ranges(d32(u.decomposition,lambda c:o.decomposition(c).replace(' ',',')) if 0 else (lambda c:'' if u.decomposition(c)==o.decomposition(c) else (o.decomposition(c).replace(' ',',') or '-')),''))
names=[]
prev=-1
for c in range(0x110000):
    try:n=u.name(chr(c))
    except ValueError: continue
    if n.startswith('CJK UNIFIED IDEOGRAPH-') or 0xac00<=c<0xd7a4: continue
    names.append((c,n))
# front coding of the names in code order, with word table
words=collections.Counter(w for c,n in names for w in n.split(' '))
wl=[w for w,k in words.most_common()]
idx={w:i for i,w in enumerate(wl)}
B='0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ!#$%&()*+,-./:;<=>?[]^_{|}~'
hi=len(B)//2
def enc(i):
    # first digits below hi continue, last digit is >=hi
    s=B[hi+i%hi]; i//=hi
    while i: s=B[i%hi]+s; i//=hi
    return s
out.append('@words'); out.append(' '.join(wl))
out.append('@names')
l=[];p=-1
for c,n in names:
    d=c-p-1; p=c
    l.append(('%x'%d if d else '')+' '+''.join(enc(idx[w]) for w in n.split(' ')))
out.append('\t'.join(l))

import re
al=[];sq=[]
for e in open('/usr/share/perl/5.38/unicore/Name.pl',encoding='latin1').read().split('\n\n'):
    m=re.match(r"^(?:return <<'END';\n)?([0-9A-F ]+)\n([^\n]+)$",e.strip('\n'))
    if not m: continue
    cs=[int(x,16) for x in m[1].split()]; n=m[2]
    try: r=u.lookup(n)
    except KeyError: continue
    if r!=''.join(map(chr,cs)): continue
    if len(cs)>1: sq.append((cs,n))
    elif u.name(chr(cs[0]),None)!=n: al.append((cs,n))
out.append('@aliases'); out.append('\t'.join(' '.join('%x'%c for c in cs)+'='+n for cs,n in al))
out.append('@sequences'); out.append('\t'.join(' '.join('%x'%c for c in cs)+'='+n for cs,n in sq))
open(sys.argv[1],'w',encoding='utf8').write('\n'.join(out)+'\n')
print(sum(map(len,out)),len(names),len(wl),len(al),len(sq))
