class R:
    def __repr__(s): return "<\U0010f000\ud800>"
    __str__=__repr__
r=R()
import collections,types,functools,itertools,enum,dataclasses,traceback,io,sys,string,textwrap,typing,weakref,contextvars,threading,array,re,json,ast,operator,statistics
C=collections.namedtuple("C","a b")
@dataclasses.dataclass
class D: x:object
class E(enum.Enum): A=r
N="N\U0010f800"
T=type(N,(),{}); T2=type(N,(list,),{}); T3=type(N,(dict,),{}); T4=type(N,(bytearray,),{}); T5=type(N,(set,),{}); T6=type(N,(collections.deque,),{});
for x in ([r],(r,),{r},frozenset({r}),{1:r},{1:r}.values(),{1:r}.keys(),{r:1}.items(),{r:1}.keys(),collections.deque([r]),collections.OrderedDict({1:r}),collections.Counter([r]),collections.defaultdict(int,{1:r}),collections.ChainMap({1:r}),C(r,1),D(r),E.A,types.SimpleNamespace(a=r),functools.partial(print,r),slice(r),T,T2([r]),T3({1:r}),T4(b"a"),T5([r]),T6([r]),Exception(r),KeyError(r),T.__mro__,types.ModuleType("m\U0010f000"),types.MappingProxyType({1:r}),typing.List[T],list[T],T|int,itertools.count(1),operator.attrgetter(N),operator.itemgetter(r),operator.methodcaller(N,r),contextvars.ContextVar(N),array.array("u","\U0010f000"),re.compile("\U0010f800a"),ast.Constant("\U0010f000"),threading.Thread(name=N),type("x",(),{"__slots__":()}),BaseExceptionGroup(N,[ValueError(r)]),string.Template(N),memoryview,staticmethod(r),classmethod(r)):
    for f in (repr,str,format,ascii,lambda x:"%s %r"%(x,x)):
        try: s=f(x)
        except Exception as e: s=type(e).__name__+":"+str(e)
        print(len(re.sub("0x[0-9a-f]+","0x",s)),ascii(re.sub("0x[0-9a-f]+","0x",s)))
def f(): pass
f.__name__=f.__qualname__="g\U0010f000"
for x in (f,f.__get__(1),):print(ascii(re.sub("0x[0-9a-f]+","0x",repr(x))),len(f.__qualname__))
b=io.StringIO()
try: raise type("E\U0010f000",(Exception,),{})("\U0010f800 \ud800")
except Exception as e: e.add_note("\U0010f000"); traceback.print_exc(file=b); print(ascii(b.getvalue().replace(__file__,"FILE")))
for c in ("getattr(1,N)","[].index(r)","{}[N]","f(N=1)","f(**{N:1})","int(N)","float(N)","T.zz","T().zz","setattr(1,N,2)","__import__(N)","open(N)","T()+1","T()()","len(T())","''.join([T()])","T()<T()","sum([T()])","bytes(T())","compile(N,N,'exec')","globals().__getitem__(N)","operator.attrgetter(N)(1)","object.__new__(T,1)","'%d'%T()","'{x}'.format()","format(1,N)","int('1',T())","isinstance(1,T())","super(T,1)","ord(N)","getattr(sys,N)","f.__getattribute__(N)","complex(N)","bytes(N,'ascii')","bytes(N,N)","N.encode(N)","N.encode('utf-8',N)","exec(N)","type(N,(),{'__slots__':('a',)})().b","type(N,(int,T5),{})","{**T()}","f(*T())","iter(T())","next(T())","hash(T5())","T[1]","T()[1]","T().__class__.__name__.encode('utf-8','surrogatepass')","dict([T()])","max(T(),1)","round(T())","abs(T())","-T()","1 in T()","sorted([T(),T()])","(lambda **k:k)(**{N:N})","(lambda a:a)(**{N:N})","C(**{N:1})","json.dumps(T())","json.loads(N)","re.compile('('+N)","enumerate(T())","'a'.replace(T(),'')","range(T())","print(1,file=T())"):
    try: s=ascii(eval(c))
    except BaseException as e: s=type(e).__name__+" "+ascii(str(e))+ascii([a for a in e.args if isinstance(a,(str,int))])
    print(c[:40],re.sub("0x[0-9a-f]+","0x",s))
