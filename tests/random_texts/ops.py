"""Random calls of the methods of `str` and of the functions that take texts, with lone surrogates and characters of the private plane that
`VM/Points.lean` uses. `ops.py SEED COUNT` prints one line for each; `compare.py` runs it with two interpreters."""
import sys,random,io,json,re,pickle,marshal,string,textwrap,unicodedata,itertools,operator,codecs,os,time
seed=int(sys.argv[1]); N=int(sys.argv[2]); R=random.Random(seed)
A=["\ud800","\udfff","\udc80","\udcff","\U0010f000","\U0010f7ff","\U0010f800","\U0010f801","\U000f1800","\U0010ffff","\U00010000","a","B","é","ß"," ","\n","%","{","}","0","1","\t","İ","ﬁ","\x00","-","."]
W=[3,2,2,1,4,2,4,2,1,2,1,4,2,2,1,3,1,1,1,1,1,1,1,1,1,1,1,1]
def t(m=6): return "".join(R.choices(A,W,k=R.randint(0,m)))
def sh(x,d=0):
    if isinstance(x,BaseException):
        return type(x).__name__+":"+ascii(str(x))+(ascii([getattr(x,k,None) for k in("object","start","end","reason","encoding")]) if isinstance(x,UnicodeError) else "")
    if isinstance(x,(io.IOBase,re.Match,re.Pattern)): return type(x).__name__
    return ascii(x)
def sub(s):
    if not s: return t(2)
    i=R.randint(0,len(s)); return s[i:i+R.randint(0,3)] if R.random()<.7 else t(2)
def idx(): return R.randint(-8,9)
def seq(): return [t(3) for _ in range(R.randint(0,4))]
E8=["strict","ignore","replace","backslashreplace","xmlcharrefreplace","namereplace","surrogateescape","surrogatepass"]
EN=["utf-8","utf-16","utf-16-le","utf-32","utf-32-be","latin-1","ascii","utf-7","unicode-escape","raw-unicode-escape","cp1252","shift_jis","gb18030","idna","punycode","utf-8-sig","big5","iso2022_jp","euc_jp","hz","mbcs"]
class S(str): pass
class M(dict): pass
def fmt():
    return "".join(R.choice(["%s","%r","%a","%5s","%-7s","%.2s","%8.1r","%c","%%",t(2).replace("%","")]) for _ in range(R.randint(1,4)))
def ffmt():
    return "".join(R.choice(["{}","{!r}","{!a}","{!s:>6}","{:%s<7}"%R.choice(A[:14]),"{:^8.2}",t(2).replace("{","").replace("}","")]) for _ in range(R.randint(1,4)))
def op():
    s=t(8); 
    if R.random()<.1: s=S(s)
    k=R.randrange(len(OPS)); return s,OPS[k]
OPS=[]
def o(f): OPS.append(f); return f
for n in "capitalize casefold isalnum isalpha isascii isdecimal isdigit isidentifier islower isnumeric isprintable isspace istitle isupper lower swapcase title upper split rsplit splitlines strip lstrip rstrip __len__ __hash__ __repr__ __str__".split():
    if n=="__hash__": OPS.append(lambda s:hash(s)==hash("".join(list(s)))); continue
    OPS.append(lambda s,n=n:getattr(s,n)())
for n in "strip lstrip rstrip partition rpartition removeprefix removesuffix __contains__ __add__ __eq__ __lt__ __ge__ __ne__ __gt__ __le__".split():
    OPS.append(lambda s,n=n:getattr(s,n)(sub(s)))
for n in "count find rfind index rindex startswith endswith".split():
    OPS.append(lambda s,n=n:getattr(s,n)(sub(s),idx(),idx())); OPS.append(lambda s,n=n:getattr(s,n)(sub(s)))
for n in "startswith endswith".split(): OPS.append(lambda s,n=n:getattr(s,n)((sub(s),sub(s)),idx()))
for n in "ljust rjust center".split(): OPS.append(lambda s,n=n:getattr(s,n)(R.randint(0,12),R.choice(A))); OPS.append(lambda s,n=n:getattr(s,n)(R.randint(0,12)))
o(lambda s:s.zfill(R.randint(0,12)))
o(lambda s:s.expandtabs(R.randint(0,5)))
o(lambda s:s.split(sub(s),R.randint(-1,3)))
o(lambda s:s.rsplit(sub(s),R.randint(-1,3)))
o(lambda s:s.rsplit(None,R.randint(-1,2)))
o(lambda s:s.split(None,R.randint(-1,2)))
o(lambda s:s.splitlines(True))
o(lambda s:s.replace(sub(s),t(2)))
o(lambda s:s.replace(sub(s),t(2),R.randint(0,2)))
o(lambda s:s.join(seq()))
o(lambda s:s[idx()])
o(lambda s:s[idx():idx()])
o(lambda s:s[idx():idx():R.choice([-2,-1,1,2,3])])
o(lambda s:s*R.randint(0,3))
o(lambda s:s+t(3))
o(lambda s:sorted(s))
o(lambda s:sorted(seq()))
o(lambda s:[ord(c) for c in s])
o(lambda s:list(reversed(s)))
o(lambda s:s.translate({ord(c):R.choice([None,t(2),ord(R.choice(A))]) for c in R.sample(A,5)}))
o(lambda s:str.maketrans(t(2),t(2),t(2)))
o(lambda s:str.maketrans({c:t(2) for c in R.sample(A,3)}))
o(lambda s:s.encode(R.choice(EN),R.choice(E8)))
o(lambda s:s.encode(R.choice(EN)))
o(lambda s:s.encode("utf-8","surrogatepass"))
o(lambda s:s.encode("utf-16-be","surrogatepass").decode("utf-16-be","surrogatepass")==s)
@o
def dec(s):
    e=R.choice(EN); b=s.encode(R.choice(["utf-8","utf-16","utf-32","utf-7","unicode-escape","raw-unicode-escape"]),"surrogatepass" if R.random()<.7 else "replace"); b=bytes(b); 
    if R.random()<.3 and b: b=b[:R.randrange(len(b))]
    return b.decode(e,R.choice(E8))
@o
def inc(s):
    e=R.choice(EN[:10]+["utf-8-sig","shift_jis"]); b=s.encode("utf-8" if R.random()<.5 else e,"surrogatepass" if e[:3]=="utf" and e!="utf-7" else "replace"); d=codecs.getincrementaldecoder(e)(R.choice(E8)); out=[]
    for i in range(0,len(b),2): out.append(d.decode(b[i:i+2]))
    out.append(d.decode(b"",True)); return out
o(lambda s:fmt()%tuple(R.choice([t(3),R.choice(A),65]) for _ in range(R.randint(1,3))))
o(lambda s:ffmt().format(t(3),t(2),t(3),t(3)))
o(lambda s:format(s,R.choice([">9","^9",".2","\ud800<9","\U0010f000^9.3","é=9","5s","\U0010f800>12s"])))
o(lambda s:f"{s!r:>9}|{s:{R.choice(A[:9])}<9}")
o(lambda s:("%("+sub(s).replace(")","").replace("(","")+")s")%M({s:1}))
o(lambda s:"{0[%s]}{1}"%sub(s).replace("]","").format({s:1},s))
o(lambda s:"{a.%s}"%sub(s).format(a=re))
o(lambda s:int(s))
o(lambda s:float(s))
o(lambda s:complex(s))
o(lambda s:ord(s))
o(lambda s:ascii(s))
o(lambda s:repr(s))
o(lambda s:eval(repr(s))==s)
o(lambda s:bytes(s,"utf-8"));o(lambda s:chr(ord(s[0])))
o(lambda s:json.dumps([s,{s:1}]))
o(lambda s:json.dumps(s,ensure_ascii=False))
o(lambda s:json.loads(json.dumps(s))==s)
o(lambda s:json.loads(json.dumps(s,ensure_ascii=False)))
o(lambda s:json.loads(json.dumps(s,ensure_ascii=False)[:R.randint(0,12)]))
o(lambda s:json.loads(s))
o(lambda s:json.JSONDecoder().raw_decode(s+" [1]",len(s)+1))
o(lambda s:json.scanner.c_make_scanner(json.JSONDecoder())(s+'"'+s+'"',len(s)))
for p in range(6): o(lambda s,p=p:pickle.dumps([s,s+"a"],p))
o(lambda s,p=p:pickle.loads(pickle.dumps(s,p))==s)
o(lambda s:marshal.dumps((s,),2))
o(lambda s:marshal.loads(marshal.dumps(s)))
P=[lambda s:re.escape(sub(s)),lambda s:"["+"".join(R.choices(A[:12],k=3))+"]",lambda s:"[\ud800-\udfff]",lambda s:"[\U0010f000-\U0010f800]+",lambda s:".",lambda s:r"\W",lambda s:r"(?i)"+re.escape(sub(s)),lambda s:r"\b",lambda s:"[^a\ud800]",lambda s:"(.)(.)",lambda s:r"(.)\1",lambda s:"(?<=\U0010f000).",lambda s:r"\ud800|\U0010f000",lambda s:t(3)]
o(lambda s:re.findall(R.choice(P)(s),s))
o(lambda s:re.split(R.choice(P)(s),s))
o(lambda s:[(m.span(),m.group(),m.start()) for m in re.finditer(R.choice(P)(s),s)])
o(lambda s:re.sub(R.choice(P)(s),lambda m:"<"+m.group()+">",s))
o(lambda s:re.subn(R.choice(P)(s),t(2).replace("\\",""),s,count=R.randint(0,2)))
o(lambda s:repr(re.compile(R.choice(P)(s)).search(s,R.randint(0,5),R.randint(0,9))))
o(lambda s:re.escape(s))
o(lambda s:repr(re.compile(R.choice(P)(s))))
o(lambda s:re.sub(".",t(2)+r"\g<0>",s))
o(lambda s:re.compile(s).pattern==s)
o(lambda s: re.compile("(?P<n>.)"+R.choice(P)(s)).match(s).groupdict())
@o
def sio(s):
    f=io.StringIO(s,newline=R.choice([None,"","\n","\r\n"])); r=[]
    for _ in range(5):
        k=R.randrange(8)
        if k==0: r.append(f.read(R.randint(-1,4)))
        elif k==1: r.append(f.write(t(3)))
        elif k==2: r.append(f.seek(R.randint(0,6)))
        elif k==3: r.append(f.readline(R.randint(-1,4)))
        elif k==4: r.append(f.tell())
        elif k==5: r.append(f.truncate(R.randint(0,5)))
        elif k==6: r.append(f.getvalue())
        else: r.append(f.__getstate__()[:3])
    r.append(f.getvalue()); return r
@o
def tio(s):
    e=R.choice(["utf-8","utf-16","utf-16-le","utf-32","utf-7","utf-8-sig"]); f=io.TextIOWrapper(io.BytesIO(),e,"surrogatepass",newline=R.choice([None,"","\n","\r\n"]),write_through=R.random()<.3); f._CHUNK_SIZE=R.choice([1,3,8,100]); r=[f.write(s),f.write(t(3))]; f.seek(0); c=[]
    for _ in range(5):
        k=R.randrange(5)
        if k==0: r.append(f.read(R.randint(-1,4)))
        elif k==1: r.append(f.readline(R.randint(-1,4)))
        elif k==2: c.append(f.tell()); r.append(c[-1])
        elif k==3 and c: r.append(f.seek(R.choice(c)))
        else: r.append(f.read(1))
    f.flush(); r.append(f.buffer.getvalue()); return r
for n in ("name category bidirectional combining mirrored decomposition numeric decimal digit east_asian_width").split(): o(lambda s,n=n:[getattr(unicodedata,n)(c,"?") if n in("name","numeric","decimal","digit") else getattr(unicodedata,n)(c) for c in s])
for n in "NFC NFD NFKC NFKD".split(): o(lambda s,n=n:(unicodedata.normalize(n,s),unicodedata.is_normalized(n,s)))
o(lambda s:unicodedata.name(s))
o(lambda s:unicodedata.lookup(s))
o(lambda s:os.fsencode(s))
o(lambda s:os.fsdecode(s.encode("utf-8","surrogatepass")))
o(lambda s:os.path.join(s,t(2)))
o(lambda s:os.stat("/nonexistent"+s))
o(lambda s:open("/nonexistent/"+s))
o(lambda s:textwrap.wrap(s*3,5))
o(lambda s:string.Template("$a"+s).substitute(a=t(2)))
o(lambda s:getattr(re,s))
o(lambda s:setattr(S,s,1) or getattr(S,s))
o(lambda s:vars(type(s or "a",(),{s:1})).get(s))
o(lambda s:type(s,(),{}).__name__)
o(lambda s:repr(type(s,(),{})))
o(lambda s:{s:1,s+"a":2})
o(lambda s:(lambda **k:k)(**{s:1}))
o(lambda s:(lambda a:a)(**{s:1}))
o(lambda s:{s:1}[t(2)])
o(lambda s:{*s,*t(3)}=={*list(s)})
o(lambda s:dict.fromkeys(s))
o(lambda s:max(s,default=0))
o(lambda s:list(enumerate(s)))
o(lambda s:exec("x="+repr(s)+";y='"+s.replace("\\","").replace("\n","").replace("'","")+"'",d:={}) or (d["x"],d["y"]))
o(lambda s:compile(s,s,"exec").co_filename)
o(lambda s:eval("f'"+s.replace("\\","").replace("\n","").replace("'","")+"'"))
o(lambda s:__import__(s))
o(lambda s:SyntaxError(s))
o(lambda s:KeyError(s))
o(lambda s:repr(ValueError(s)))
o(lambda s:OSError(2,s,s))
o(lambda s:str(OSError(2,s,s)));o(lambda s:str(UnicodeEncodeError("a",s,0,R.randint(1,2),s)))
o(lambda s:str(UnicodeTranslateError(s,R.randint(0,2),1+R.randint(0,2),s)))
o(lambda s:time.strftime(s.replace("%","")+"%Y",(2020,1,1,1,1,1,1,1,1)))
import datetime,csv,struct,array,decimal,html,shlex,difflib,ast,base64,binascii,urllib.parse,collections,heapq,hashlib,hmac,sqlite3,xml.etree.ElementTree as ET,pprint,tokenize,ctypes,locale,types,configparser,zlib
o(lambda s:datetime.date(2020,1,2).strftime(s.replace("%","")+"%d"))
o(lambda s:datetime.datetime.fromisoformat("2020-01-02"+(s or "T")[0]+"03:04"))
o(lambda s:datetime.date.fromisoformat(s))
o(lambda s:datetime.timezone(datetime.timedelta(0),s))
o(lambda s:format(datetime.datetime(2020,1,1),s))
o(lambda s:datetime.datetime(2020,1,1).isoformat(s))
o(lambda s:datetime.datetime(2020,1,1).isoformat(s[:1]))
@o
def cs(s):
    f=io.StringIO(newline=""); w=csv.writer(f,delimiter=R.choice([","]+A[:9]),quotechar=R.choice(['"']+A[:9]),quoting=R.choice([0,1,2])); w.writerow([s,t(3),1]); v=f.getvalue(); return v,list(csv.reader([v])),list(csv.reader([v],delimiter=R.choice([","]+A[:9])))
o(lambda s:array.array("u",s))
o(lambda s:array.array("u",s).tobytes())
o(lambda s:array.array("u",s).tounicode())
o(lambda s:array.array("u",s).index(s[-1]))
o(lambda s:decimal.Decimal(s))
o(lambda s:format(decimal.Decimal("1234.5"),(s[:1]+">12")))
o(lambda s:decimal.getcontext().create_decimal(s))
o(lambda s:html.escape(s))
o(lambda s:html.unescape("&#x10F000;&#xF1800;&#xD800;"+s))
o(lambda s:shlex.split(s))
o(lambda s:shlex.quote(s))
o(lambda s:difflib.get_close_matches(s,seq()))
o(lambda s:ast.literal_eval(ascii(s)))
o(lambda s:ast.unparse(ast.parse(ascii(s))))
o(lambda s:ast.dump(ast.parse("x="+repr(s))));o(lambda s:ast.unparse(ast.parse(repr(s)))==repr(s))
o(lambda s:base64.b64decode(s))
o(lambda s:binascii.unhexlify(s))
o(lambda s:urllib.parse.quote(s))
o(lambda s:urllib.parse.unquote(urllib.parse.quote(s,errors="surrogatepass"),errors="surrogatepass"))
o(lambda s:urllib.parse.urlsplit("http://a/"+s))
o(lambda s:sorted(collections.Counter(s).items()))
o(lambda s:heapq.nsmallest(3,s))
o(lambda s:hashlib.new(s))
o(lambda s:hmac.compare_digest(s,s))
@o
def sq(s):
    c=sqlite3.connect(":memory:"); return c.execute("select ?,length(?1),?||'x'",(s,t(2))).fetchall()
@o
def sq2(s):
    c=sqlite3.connect(":memory:"); c.create_function("f",1,lambda x:x+x); return c.execute("select f('"+s.replace("'","")+"')").fetchall()
o(lambda s:ET.tostring(ET.fromstring("<a b=\"\U0010f000\">\U0010f800"+s+"</a>"),"unicode")); 
@o
def et(s): e=ET.Element(s); e.text=t(2); e.set(t(1),t(2)); return ET.tostring(e,"unicode")
o(lambda s:[e.text for e in ET.fromstring("<a>&#x10F000;&#x10F800;&#xF1800;"+s.replace("<","")+"</a>").iter()])
o(lambda s:pprint.pformat([s*5,{s:s}],width=20))
o(lambda s:[tuple(x)[:4] for x in tokenize.generate_tokens(io.StringIO("x='"+s+"' #"+s+"\n").readline)])
o(lambda s:ctypes.create_unicode_buffer(s).value)
o(lambda s:ctypes.create_unicode_buffer(s)[:])
o(lambda s:ctypes.c_wchar(s).value)
o(lambda s:ctypes.c_wchar_p(s).value)
o(lambda s:ctypes.sizeof(ctypes.create_unicode_buffer(s)))
o(lambda s:locale.strxfrm(s))
o(lambda s:(lambda x:(x>0)-(x<0))(locale.strcoll(s,sub(s))));
o(lambda s:repr(types.SimpleNamespace(**{s:s})))
o(lambda s:repr(types.ModuleType(s)))
o(lambda s:collections.namedtuple(s,"a"))
o(lambda s:collections.namedtuple("a",s))
o(lambda s:string.capwords(s))
o(lambda s:list(string.Formatter().parse(s)))
o(lambda s:s.isidentifier())
o(lambda s:sys.intern(s)is not None)
o(lambda s:s.format())
o(lambda s:s.format_map({}))
o(lambda s:codecs.charmap_encode(s,"strict",codecs.charmap_build("".join(A[:20]))))
o(lambda s:codecs.charmap_decode(bytes(range(9)),"strict","".join(A[:9])))
o(lambda s:codecs.escape_decode(ascii(s)))
o(lambda s:codecs.unicode_escape_decode(ascii(s)[:R.randint(0,14)]))
o(lambda s:codecs.raw_unicode_escape_decode(s))
o(lambda s:codecs.utf_7_encode(s))
o(lambda s:codecs.encode(s,"rot13"))
o(lambda s:codecs.readbuffer_encode(s))
o(lambda s:os.environ.__setitem__("ZZ",s) or (os.environ["ZZ"],os.environb[b"ZZ"]))
o(lambda s:os.putenv(s,s))
o(lambda s:os.path.splitext(s))
o(lambda s:os.path.basename(s))
o(lambda s:os.path.normpath(s))
o(lambda s:struct.calcsize(s))
o(lambda s:struct.pack(s,1))
o(lambda s:getattr(s,"__getnewargs__")())
o(lambda s:operator.attrgetter(s+".b")(re))
o(lambda s:operator.itemgetter(R.randint(0,4),0)(s))
o(lambda s:len(s))
o(lambda s:len(s+s))
o(lambda s: memoryview(s))
o(lambda s:print(s,file=(f:=io.StringIO()),end=t(1)) or f.getvalue())
o(lambda s:textwrap.dedent(" "+s))
o(lambda s:textwrap.shorten(s*4,6))
o(lambda s:slice(s))
o(lambda s:list(zip(s,sub(s))))
o(lambda s:bytearray(s,"utf-16-le","surrogatepass"))
o(lambda s:list(map(str.upper,s)))
o(lambda s:[*itertools.groupby(s)][0][0])
o(lambda s:list(itertools.batched(s,2)))
o(lambda s:list(itertools.permutations(s,2))[:3])
o(lambda s:sum(map(len,s.splitlines())))
o(lambda s:any(c in s for c in t(2)))
o(lambda s:str(s.encode("utf-8","surrogatepass"),"utf-8","surrogatepass"))
o(lambda s:(it:=iter(s),next(it),it.__reduce__()[1:],it.__setstate__(2),list(it))[1:])
import inspect
for n in range(N):
    st=R.getstate(); k=n%len(OPS) if n<len(OPS) else R.randrange(len(OPS)); f=OPS[k]
    R.seed(seed*1000003+n); s=t(8)
    if R.random()<.05: s=S(s)
    try: r=sh(f(s))
    except RecursionError: r="REC"
    except BaseException as x: r=sh(x)
    r=re.sub(r" at 0x[0-9a-f]+","",r)
    print(n,k,f.__code__.co_firstlineno,ascii(s),"->",r[:400])
    R.setstate(st)
