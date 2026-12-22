import difflib, unittest, io, re, inspect, logging, warnings, functools
def T(f):
    try: print(repr(f()))
    except Exception as e: print(type(e).__name__, e)
a="one\ntwo\nthree\nfour\nfive\nsix\nseven\neight\nnine\n".splitlines(True); b="zero\none\ntree\nfour\nfive\nsix\nseven\neight\nnine!\nten\n".splitlines(True)
for f in (difflib.unified_diff,difflib.context_diff): print("".join(f(a,b,"x","y",n=1)))
print("".join(difflib.ndiff(a,b))); d=list(difflib.ndiff(a,b)); T(lambda:list(difflib.restore(d,1))==a and list(difflib.restore(d,2))==b)
T(lambda:difflib.get_close_matches("appel",["ape","apple","peach","puppy"])); s=difflib.SequenceMatcher(None,"private Thread x","private volatile Thread"); T(lambda:(s.ratio(),s.quick_ratio(),s.get_opcodes(),s.get_matching_blocks()))
T(lambda:difflib.SequenceMatcher(lambda c:c==" "," abcd","abcd abcd").find_longest_match())
# a comment
@functools.lru_cache
def g(x,
      y=2):
    "doc"

    if x:
        return y
    # tail
    return 0

class CC(object):
    def m(self): return 1

    z = lambda q: q

T(lambda:inspect.getsource(g)); T(lambda:inspect.getsource(CC)); T(lambda:inspect.getsource(CC.m)); T(lambda:inspect.getsourcelines(CC.m)[1]); T(lambda:inspect.getsource(len))
class A(unittest.TestCase):
    @classmethod
    def setUpClass(cls): cls.k=3; cls.addClassCleanup(print,"cc")
    @classmethod
    def tearDownClass(cls): print("tdc")
    def setUp(self): self.addCleanup(lambda:None)
    def test_a(self):
        "short doc"
        self.assertEqual(self.k,3)
    def test_dict(self): self.assertEqual({"a":1,"b":[1,2]},{"a":1,"b":[1,3]})
    def test_str(self): self.assertEqual("hello world","hello wurld")
    def test_multi(self): self.assertEqual("a\nb\nc\n","a\nx\nc\n")
    def test_set(self): self.assertEqual({1,2},{2,3})
    def test_len(self): self.assertEqual([1,2],[1,2,3])
    def test_tup(self): self.assertTupleEqual((1,),(1,2),"why")
    def test_int(self): self.assertEqual(1,2,"msg")
    def test_logs(self):
        with self.assertLogs("x","INFO") as c: logging.getLogger("x").info("hi %d",1)
        self.assertEqual(c.output,["INFO:x:hi 1"])
    def test_warns(self):
        with self.assertWarns(UserWarning): warnings.warn("x")
        self.assertRaises(ValueError,int,"z")
        with self.assertRaises(KeyError): pass
    def test_raises2(self): self.assertRaisesRegex(ValueError,"nope",int,"z")
    def test_count(self): self.assertCountEqual([1,1,2],[1,2,2])
    def test_in(self): self.assertIn(5,[1,2])
    def test_almost(self): self.assertAlmostEqual(1.0,1.1)
    @unittest.expectedFailure
    def test_xf(self): self.fail("x")
    @unittest.expectedFailure
    def test_us(self): pass
    @unittest.skipIf(True,"nah")
    def test_sk(self): pass
    def test_sub(self):
        for i in range(4):
            with self.subTest("m",i=i): self.assertNotEqual(i%2,0)
    def test_err(self): {}["k"]
    def test_cleanup(self): self.addCleanup(lambda:1/0)
@unittest.skip("cls")
class B(unittest.TestCase):
    def test_x(self): pass
class C(unittest.TestCase):
    @classmethod
    def setUpClass(cls): raise RuntimeError("no")
    def test_x(self): pass
class D(unittest.IsolatedAsyncioTestCase):
    async def asyncSetUp(self): self.v=1
    async def test_as(self): self.assertEqual(self.v,1)
for v in (0,1,2):
    o=io.StringIO(); L=unittest.defaultTestLoader; r=unittest.TextTestRunner(stream=o,verbosity=v).run(unittest.TestSuite(map(L.loadTestsFromTestCase,(A,B,C,D))))
    t=re.sub(r"in [\d.]+s","in Xs",o.getvalue()); t=re.sub(r"\n *[\^~]+(?=\n)","",t); print(t.replace(__file__,"FILE")); print(r)
