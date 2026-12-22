# Formats, line reading, codecs, json, struct, pickle: the short ways taken for common cases give what the general ones do.
import io,random,json,struct,pickle,itertools,math,hashlib
r=random.Random(5); o=[]
F=['%d','%5d','%-5d','%05d','%s','%5s','%-7s','%05s','%.2f','%8.3f','%-9.1f|','%09.2f','%e','%.0e','%12.4e','%g','%.3g','%10g','%.0f','%f','%-05d','%5.3d','%+d','% d','%5%','%.3s','%x','%5.f','%.f']
V=[0,1,-1,42,-7,10**17,-10**17,10**19,1.5,-0.0,0.0,2.5,0.125,1e22,1e-7,-3.14159,1e300,5e-324,float('inf'),float('nan'),0.05,0.5,1.5,99.995,'','ab','é€x',None,True]
for f in F:
    for v in V:
        try: x=f%(v,)
        except Exception as e: x=repr(e)
        o.append(x)
        try: x=f%v
        except Exception as e: x=repr(e)
        o.append(x)
for i in range(1000):
    v=struct.unpack('d',struct.pack('Q',r.getrandbits(64)))[0] if i%2 else r.uniform(-1e6,1e6)*10**r.randint(-8,8)
    p=r.randint(0,20); o.append('%.*f'%(p,v) if abs(v)<1e50 else ''); o.append('%%.%de'%p%v); o.append('%%.%dg'%p%v); o.append(format(v,'.%dg'%(p+1))); o.append(format(v,'012.%de'%p)); o.append(format(v,'#.%dg'%p)); o.append(format(v,'.%d%%'%(p%5)) if abs(v)<1e50 else '')
    o.append(repr(round(v,p%6)) if v==v and abs(v)<1e50 else '')
for i in range(400):
    n=r.getrandbits(r.randint(1,130))*r.choice([1,-1]); o.append((hash(n),hash(n%2**61),{n:1}[n])); 
o.append([hash(x) for x in (2**61-1,2**61-2,-(2**61-1),-(2**61),2**61,2**62,-2**63,2**64,2**31,-2**31,2**31-1,-1,-2,-2**61+0,-(2**61-1)-1)])
T='ab\ncé\r\nd\re€\n\n\rx😀y\r'
for nl in (None,'','\n','\r','\r\n'):
    s=io.StringIO(T,newline=nl); o.append(list(s)); s.seek(0)
    while 1:
        l=s.readline(3); o.append((l,s.tell()))
        if not l: break
    s.seek(4); o.append((s.readline(),s.tell(),s.read(2),s.tell(),s.readline(),s.tell())); s.write('ZZ'); o.append(s.getvalue())
    s=io.StringIO('a\r\nb\rc\nd',newline=nl); o.append(list(s)); s.seek(1); o.append((s.readline(1),s.readline(),s.readline(100),s.tell()))
for e in ('utf-16','utf-16-le','utf-16-be','utf-32','utf-32-le','utf-32-be'):
    for t in ('','abc','é€😀\U0010ffff\uffff\ud7ff\ue000',T*3):
        b=t.encode(e); o.append(b); assert b.decode(e)==t
        for c in (b[:-1],b[:-2],b[:-3],b[2:],b[1:]):
            for er in ('strict','replace','ignore'):
                try: o.append(c.decode(e,er))
                except UnicodeError as x: o.append(str(x))
    for er in ('strict','replace','surrogatepass','backslashreplace'):
        try: o.append('a\ud800b\udc00'.encode(e,er))
        except UnicodeError as x: o.append(str(x))
o.append(b'\xfe\xff\x00a\xd8\x3d\xde\x00'.decode('utf-16')); o.append(b'\xff\xfe\x00\x00\x41\0\0\0'.decode('utf-32')); 
J=[None,True,1,-5,10**30,1.5,1e100,-0.0,'a"b\\c\n\x01\x7fé😀',{'a':[],'b':{},1:2,None:3,1.5:4,True:5},[[1,[2]],()],'\x7f','plain']
for v in J:
    for k in (dict(),dict(ensure_ascii=False),dict(indent=2),dict(separators=(',',':'),sort_keys=False)):
        t=json.dumps(v,**k); o.append(t); o.append(json.loads(t))
for t in ('nul','null','tru','truex','-','-1','1.','1.5e','1e5','01','-0','-0.0','NaN','Infinity','-Infinity','-Infinit','"a\\u00e9\\ud83d\\ude00"','[1,2','{"a":1,}','123456789012345678901234567890','1.7976931348623157e309'):
    try: o.append(repr(json.loads(t)))
    except ValueError as x: o.append(str(x))
for f,a in (('<hHiIqQbB',(-3,65535,-2**31,2**32-1,-2**63,2**64-1,-128,255)),('>hHiIqQbB',(-3,65535,-2**31,2**32-1,-2**63,2**64-1,-128,255)),('nN',(-5,5)),('>efd',(1.5,-2.25,1e-300)),('3h',(1,2,-3))):
    b=struct.pack(f,*a); o.append(b); o.append(struct.unpack(f,b))
for n in (1,3,8,9,16,65): 
    for v in (0,1,-1,-(1<<(8*n-1)),(1<<(8*n-1))-1):
        for e in ('big','little'): b=v.to_bytes(n,e,signed=True); o.append(b); o.append((int.from_bytes(b,e),int.from_bytes(b,e,signed=True)))
o.append(pickle.dumps([1,2**31,-2**31,2**40,-1,-129,1.5,'aé',b'x',2**64,(1,),{2:3}],4)); o.append(pickle.dumps([2**70,-300,70000,255,256,65535,65536],2))
c=itertools.chain([1],'',(2,3),{4:5}); o.append(list(c)); o.append(list(c)); c=itertools.chain([1],5)
try: list(c)
except TypeError as x: o.append(str(x)); o.append(list(c))
for i in range(0, len(o), 250):
    print(i, hashlib.md5('\n'.join(map(repr, o[i:i + 250])).encode('utf-8', 'backslashreplace')).hexdigest())
