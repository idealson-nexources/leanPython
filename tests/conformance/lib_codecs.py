import re, zlib, gzip, hashlib, ipaddress as I, random, os, base64, io, operator
def T(f):
    try: print(repr(f()))
    except Exception as e: print(type(e).__name__, e)
for p in ["(","[a","[]","a**","*a","(?P<n","(?P<1>a)","(?P=x)","(?z)","\\","\\q","[\\q]","[b-a]","a{2,1}","(?<=a*)b","(?P<a>x)(?P<a>y)",")","\\1","(?P>x)","(?(1)a|b)","a\n(","(?i:a","x(?i)y","[a-\\d]","\\x1","(?#a","a++b","(?>a)"]: T(lambda:re.compile(p) and 1)
for p in ["x*","","a|","b*?","\\b","(a)|b","(?=a)"]: T(lambda:(re.sub(p,"-","abxd"),re.findall(p,"abxd"),re.split(p,"abxd"),[m.span() for m in re.finditer(p,"abxd")]))
T(lambda:re.match(".*","a"*300000).end()); T(lambda:re.match("(a|b)*c?","ab"*50000).end()); T(lambda:re.sub(r"\s+"," ","a   b\n c"*1000).count(" "))
data=[b"",b"a",b"abc"*1000,bytes(range(256))*20,b"hello world, "*3+b"hello",random.Random(1).randbytes(5000)]
for d in data:
    for l in (0,1,6,9):
        T(lambda:zlib.decompress(zlib.compress(d,l))==d)
    T(lambda:gzip.decompress(gzip.compress(d))==d)
T(lambda:zlib.decompress(bytes.fromhex("789ccb48cdc9c95728cf2fca49d151c840a19d1d00")[:10])); T(lambda:zlib.decompress(b"abc")); T(lambda:zlib.compress(b"a"*1000).__len__()<30)
c=zlib.compressobj(wbits=-15); x=c.compress(b"zz"*40)+c.flush(); d=zlib.decompressobj(-15); T(lambda:(d.decompress(x+b"tail"),d.unused_data,d.eof))
f=io.BytesIO(); g=gzip.GzipFile(fileobj=f,mode="wb"); g.write(b"l1\nl2"); g.close(); T(lambda:gzip.open(io.BytesIO(f.getvalue()),"rt").readlines()); T(lambda:gzip.decompress(b"xx"))
for f in [lambda:hashlib.blake2b(b"abc").hexdigest(),lambda:hashlib.blake2s(b"abc").hexdigest(),lambda:hashlib.blake2b(b"x"*300,digest_size=20,key=b"k",salt=b"s",person=b"p").hexdigest(),lambda:hashlib.blake2s(b"x"*64,key=b"kk",last_node=True).hexdigest(),lambda:hashlib.blake2b(digest_size=65),lambda:hashlib.new("blake2b",b"").hexdigest()[:9],lambda:hashlib.scrypt(b"password",salt=b"NaCl",n=1024,r=8,p=2).hex(),lambda:hashlib.scrypt(b"",salt=b"",n=3,r=1,p=1)]: T(f)
for f in [lambda:I.ip_interface("1.2.3.4/24"),lambda:I.ip_interface("1.2.3.4").network,lambda:I.ip_interface("::1/64").ip,lambda:I.ip_network("10.0.0.0/24").supernet(new_prefix=8),lambda:list(I.summarize_address_range(I.ip_address("10.0.0.1"),I.ip_address("10.0.0.9"))),lambda:list(I.collapse_addresses([I.ip_network("10.0.0.0/25"),I.ip_network("10.0.0.128/25")])),lambda:sorted(I.ip_network("10.0.0.0/29").address_exclude(I.ip_network("10.0.0.0/31"))),lambda:I.ip_network("1.0.0.0/24").with_netmask]: T(f)
r=random.Random(7); T(lambda:[r.gammavariate(a,2) for a in (.5,1,3)]+[r.betavariate(2,3),r.vonmisesvariate(1,2),r.paretovariate(3),r.weibullvariate(1,2),r.lognormvariate(0,1)])
T(lambda:os.uname()[0]); T(lambda:base64.a85encode(b"\0\0\0\0ab",adobe=True)); T(lambda:base64.a85decode(b"<~z@:B~>",adobe=True)); T(lambda:base64.b85decode(base64.b85encode(b"qwertyu"))); T(lambda:operator.index(True))
