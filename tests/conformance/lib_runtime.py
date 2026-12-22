import copy, contextlib, typing, types, abc, weakref, io, os, sys, time, inspect, dataclasses, logging, unittest, warnings, asyncio, threading, queue, concurrent.futures as cf, traceback, tempfile, pathlib, glob, shutil, contextvars, subprocess, collections
def T(f):
    try: print(repr(f()))
    except SystemExit as e: print("exit",e)
    except Exception as e: print(type(e).__name__, e)
def fn(a,b:int=2,/,c="x",*args,d,e:"str"=None,**kw)->list: "doc"; return a
s=inspect.signature(fn)
class K:
    "K doc"
    def m(self,x): "  m doc\n    more"; return x
    @classmethod
    def c(cls): pass
    @staticmethod
    def s(y): pass
    @property
    def p(self): return 1
for f in [lambda:str(s), lambda:s.parameters["b"], lambda:s.parameters["d"].kind, lambda:s.return_annotation, lambda:s.bind(1,2,3,4,d=5,z=6).arguments, lambda:s.bind(1), lambda:inspect.signature(K().m), lambda:inspect.signature(K), lambda:inspect.getdoc(K.m), lambda:inspect.isfunction(fn), lambda:inspect.ismethod(K().m), lambda:[n for n,_ in inspect.getmembers(K) if n[0]!="_"], lambda:inspect.isclass(K), lambda:inspect.getmodule(fn).__name__, lambda:inspect.unwrap(fn) is fn, lambda:inspect.iscoroutinefunction(fn), lambda:inspect.cleandoc("a\n   b\n  c"), lambda:str(inspect.signature(lambda x,*,y=1:0)), lambda:inspect.getmro(K), lambda:inspect.signature(fn).replace(return_annotation=int), lambda:inspect.getsource(fn)[:7]]: T(f)
class A: 
    def __init__(s): s.l=[1,[2]]; s.me=s
a=A(); b=copy.deepcopy(a); T(lambda:(b.l,b.l is a.l,b.me is b)); T(lambda:copy.copy(a).l is a.l); T(lambda:copy.copy((1,2)))
@contextlib.contextmanager
def cm(x):
    print("in",x)
    try: yield x*2
    except KeyError as e: print("caught",e)
    finally: print("out")
with cm(2) as v: print(v); raise KeyError("k")
@cm(1)
def deco(): return "d"
T(deco)
with contextlib.suppress(ValueError): int("x")
o=io.StringIO()
with contextlib.redirect_stdout(o): print("hid")
T(o.getvalue)
with contextlib.ExitStack() as es: es.callback(print,"cb"); es.enter_context(cm(9))
Tt=typing.TypeVar("Tt")
class G(typing.Generic[Tt]): x: Tt
class TD(typing.TypedDict,total=False): a:int
class NT(typing.NamedTuple): a:int; b:str="z"
@typing.runtime_checkable
class Pr(typing.Protocol):
    def m(self,x): ...
for f in [lambda:typing.Optional[int], lambda:typing.Union[int,str,int], lambda:int|None, lambda:typing.List[int], lambda:list[int], lambda:G[int], lambda:G[int].__origin__, lambda:typing.get_type_hints(fn), lambda:typing.get_args(dict[str,int]), lambda:typing.get_origin(typing.List[int]), lambda:TD(a=1), lambda:TD.__annotations__, lambda:NT(1), lambda:isinstance(K(),Pr), lambda:typing.Callable[[int],str], lambda:typing.Literal["a",1], lambda:typing.Annotated[int,"x"], lambda:typing.cast(int,"x"), lambda:typing.Final[int], lambda:typing.Any, lambda:Tt, lambda:typing.get_type_hints(fn,include_extras=True)["e"], lambda:typing.Tuple[int,...], lambda:typing.Type[int], lambda:typing.ClassVar[int], lambda:isinstance(1,int|str), lambda:G[int][str], lambda:TD.__optional_keys__, lambda:Pr()]: T(f)
def logs():
    o=io.StringIO(); h=logging.StreamHandler(o); h.setFormatter(logging.Formatter("%(levelname)-8s|%(name)s|%(funcName)s|%(lineno)d|%(message)s")); l=logging.getLogger("a.b"); l.addHandler(h); l.setLevel("INFO"); l.propagate=False
    l.debug("no"); l.info("x %d %s",1,"y"); l.warning("w",extra={"q":1}); 
    try: 1/0
    except ZeroDivisionError: l.exception("boom")
    l.log(25,"n"); T(lambda:(l.parent.name,l.getEffectiveLevel(),l.isEnabledFor(10),l.handlers.__len__(),l,logging.getLevelName(30))); return re.sub(r"\n *[\^~]+(?=\n)","",o.getvalue().replace(__file__,"FILE"))
import re; print(logs())
class TC(unittest.TestCase):
    def setUp(self): self.x=1
    def test_ok(self): self.assertEqual(1,self.x)
    def test_bad(self): self.assertEqual([1,2],[1,3])
    def test_err(self): raise ValueError("v")
    @unittest.skip("why")
    def test_skip(self): pass
    def test_raises(self):
        with self.assertRaisesRegex(ValueError,"a.c") as c: raise ValueError("abc")
        self.assertIn(1,[1]); self.assertAlmostEqual(1.0,1.00000001); self.assertIsNone(None); self.assertCountEqual([1,2],[2,1])
    def test_sub(self):
        for i in range(2):
            with self.subTest(i=i): self.assertTrue(i)
o=io.StringIO(); r=unittest.TextTestRunner(stream=o,verbosity=2).run(unittest.defaultTestLoader.loadTestsFromTestCase(TC)); import re; print(re.sub(r"\n *[\^~]+(?=\n)","",re.sub(r"in [\d.]+s","in Xs",o.getvalue()).replace(__file__,"FILE"))); T(lambda:(r.testsRun,len(r.failures),len(r.errors),len(r.skipped),r.wasSuccessful()))
with warnings.catch_warnings(record=True) as w: warnings.simplefilter("always"); warnings.warn("hey",DeprecationWarning); T(lambda:(w[0].category,str(w[0].message)))
async def main():
    async def w(n,t): await asyncio.sleep(t); return n
    print(await asyncio.gather(w(1,.02),w(2,.01))); t=asyncio.create_task(w(3,5)); await asyncio.sleep(0); t.cancel()
    try: await t
    except asyncio.CancelledError as e: print("canc",t.cancelled(),t.done())
    try: await asyncio.wait_for(w(1,5),.01)
    except asyncio.TimeoutError as e: print("to",repr(e))
    q=asyncio.Queue(2); await q.put(1); print(q.qsize(),await q.get(),q.empty()); d,p=await asyncio.wait([asyncio.create_task(w(1,.01)),asyncio.create_task(w(2,1))],return_when=asyncio.FIRST_COMPLETED); print(len(d),len(p)); [x.cancel() for x in p]
    l=asyncio.Lock()
    async with l: print(l.locked())
    ev=asyncio.Event(); asyncio.get_running_loop().call_later(.01,ev.set); print(await ev.wait())
    try:
        async with asyncio.TaskGroup() as tg: tg.create_task(w(1,5)); tg.create_task(bad())
    except* ValueError as eg: print(eg.exceptions)
    try:
        async with asyncio.timeout(.01): await asyncio.sleep(3)
    except TimeoutError: print("timeout")
    async def ag():
        for i in range(3): yield i
    print([x async for x in ag()],[x async for x in ag() if x]); 
    async for z in as_l(): print(z)
    f=asyncio.get_running_loop().create_future(); f.set_exception(KeyError(1)); T(lambda:f.exception()); print(await asyncio.gather(bad(),return_exceptions=True)); print(await asyncio.to_thread(lambda:7)); s=asyncio.Semaphore(1); await s.acquire(); print(s.locked())
    for c in asyncio.as_completed([w(1,.02),w(2,.01)]): print(await c)
async def bad(): raise ValueError("bad")
async def as_l(): yield "y"
asyncio.run(main())
r=[]; th=threading.Thread(target=r.append,args=(1,)); th.start(); th.join(); T(lambda:(r,th.is_alive())); 
with cf.ThreadPoolExecutor(2) as ex: T(lambda:list(ex.map(lambda x:x+1,[1,2]))); T(lambda:ex.submit(int,"x").exception())
qq=queue.PriorityQueue(); qq.put(2); qq.put(1); T(lambda:qq.get()); T(lambda:queue.Queue().get(block=False))
cv=contextvars.ContextVar("cv",default=0); tk=cv.set(5); T(cv.get); cv.reset(tk); T(cv.get); T(lambda:contextvars.copy_context().run(lambda:cv.set(3) and cv.get())); T(cv.get)
with tempfile.TemporaryDirectory() as td:
    p=pathlib.Path(td)/"a"/"b.txt"; p.parent.mkdir(); p.write_text("hé\nx"); T(lambda:(p.read_bytes(),p.stem,p.suffix,p.exists(),p.stat().st_size,p.relative_to(td),p.with_suffix(".c").name,[x.name for x in pathlib.Path(td).rglob("*.txt")],p.parts[-2:])); T(lambda:pathlib.Path(td,"zz").read_text().replace(td,"") ) if 0 else None
    shutil.copy(p,td+"/c"); T(lambda:sorted(os.listdir(td))); os.rename(td+"/c",td+"/d"); T(lambda:[os.path.basename(x) for x in glob.glob(td+"/*")].__len__()); T(lambda:[(len(d),len(f)) for _,d,f in os.walk(td)])
    with open(p,"r+b") as f: f.seek(2); f.write(b"ZZ"); f.seek(0); T(f.read); T(f.tell); f.truncate(3)
    with open(p) as f: T(lambda:f.write("x"))
    p.unlink(); T(lambda:p.exists()); T(lambda:open("/nonexistent/x"))
T(lambda:pathlib.PurePosixPath("/a/../b").joinpath("/c")); T(lambda:pathlib.Path("a")/"b"); T(lambda:pathlib.Path("a/b.tar.gz").suffixes); T(lambda:pathlib.Path("a").match("*"))
class W: pass
x=W(); wr=weakref.ref(x); T(lambda:wr() is x); T(lambda:traceback.format_exception_only(ValueError("q"))); T(lambda:sys.version_info[:2]); T(lambda:sys.getsizeof(1)>0); T(lambda:sys.maxsize)
T(lambda:subprocess.run(["echo","hi"],capture_output=True,text=True)); T(lambda:subprocess.check_output(["sh","-c","exit 3"])); T(lambda:subprocess.run("cat",shell=True,input=b"zz",stdout=subprocess.PIPE).stdout)
