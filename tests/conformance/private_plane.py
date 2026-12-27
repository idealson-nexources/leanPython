a=chr(0xF1800); b="\ud800"; r=chr(0x10F000); e=chr(0x10F800); z=chr(0x10FFFF)
print(a==b,r==b,len(r),len(b),len(e),len(r+b),ord(r),ord(b),ord(e),hash(r)==hash(b))
s="x"+r+"é"+b+e+z
print(len(s),[hex(ord(c)) for c in s],ascii(s),ascii(s[::-1]),ascii(s[1:4]),ascii(s[2]),s.index(b),s.index(e),s.find(r,2))
print({r:1,b:2,e:3}[r],{r:1,b:2,e:3}[b])
print(ascii(s.upper()),ascii(s.split("é")),ascii(s.partition(r)),ascii(s.replace(r,"QQ")),s.count(""),ascii(s.center(12,r)),ascii(s.zfill(10)))
print(ascii("%s|%5s|%-5s|%.2s|%r|%c"%(r,r,b,s,b,0x10F001)),ascii("{:>5}|{!r}|{!a}".format(r,b,r)),ascii(f"{r:*^5}{b!r}"))
print(r.encode(),b.encode("utf-8","surrogatepass"),s[:3].encode("utf-16-le"),ascii(b"\xf4\x8f\x80\x80\xff".decode("utf-8","surrogateescape")))
print(ascii(s.translate({0x10F000:"\udfff",0xd800:None})),str.maketrans(r,b),ascii(r.join("ab")),sorted([r,b,"\ue000",e,z,"a"])==["a",b,"\ue000",r,e,z])
try: b.encode()
except Exception as x: print(x)
try: r.encode("latin-1")
except Exception as x: print(x)
print(eval('len("\U0010f000\\U0010f001")'),ascii(eval("'\U0010f000'")),r.isprintable(),r.isalpha(),ascii(repr(r)),max(s)==z,min(s))
import re,json,pickle,marshal,copy
print([ascii(x) for x in re.findall("[\U0010f000-\U0010f800]",s)],re.search(b,s).span(),re.sub(r,"-",s)==s.replace(r,"-"),ascii(re.escape(s)))
print(json.dumps(s),json.loads(json.dumps(s))==s,json.loads(json.dumps(s,ensure_ascii=False))==s)
for p in range(6): assert pickle.loads(pickle.dumps(s,p))==s
assert marshal.loads(marshal.dumps(s))==s
class K: pass
k=K(); setattr(k,r,1); setattr(k,b,2); print(ascii(k.__dict__),getattr(k,r),getattr(k,b)); 
try: getattr(k,e)
except AttributeError as x: print(ascii(str(x)))
import io; f=io.StringIO(s+"\n"+r); print([len(l) for l in f],f.seek(2),ascii(f.read(3)))
f=io.TextIOWrapper(io.BytesIO(),"utf-8","surrogatepass"); f.write(s); f.seek(0); print(ascii(f.read(3)),ascii(f.read()))
it=iter(s); next(it);next(it); print(it.__length_hint__(),ascii(it.__reduce__()[1:]))
