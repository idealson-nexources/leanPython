import shlex, html, graphlib, uuid, csv, array, calendar, io, pprint, collections, timeit, gc, platform, types, dataclasses
def T(f):
    try: print(repr(f()))
    except Exception as e: print(type(e).__name__, e)
T(lambda: shlex.split("a 'b c' \"d \\\" e\" f\\ g # x")); T(lambda: shlex.split("a 'b")); T(lambda: shlex.split("a # b", comments=True)); T(lambda: shlex.join(["a b","c","it's",""]))
T(lambda: html.escape("<a href='x'>&\"")); T(lambda: html.unescape("&lt;&#39;&#x41;&amp;&eacute;&bogus;"))
g={"d":{"b","c"},"b":{"a"},"c":{"a"}}; T(lambda: sorted(graphlib.TopologicalSorter(g).static_order())[:1]); T(lambda: tuple(graphlib.TopologicalSorter({1:[2],2:[1]}).static_order()))
u=uuid.uuid5(uuid.NAMESPACE_DNS,"python.org"); T(lambda:u); T(lambda:(u.version,u.variant,u.hex,u.fields,u.bytes_le,u.urn,u.time,u.clock_seq)); T(lambda:uuid.uuid3(uuid.NAMESPACE_URL,"x")); T(lambda:uuid.UUID("zz")); T(lambda:uuid.uuid4().version); T(lambda:uuid.UUID(int=1<<128)); T(lambda:uuid.uuid1().version)
o=io.StringIO(newline=""); w=csv.writer(o); w.writerow([1,2.5,"a,b",'q"q',None,"l\nm"]); w.writerows([[""],[],["x "]]); T(o.getvalue)
T(lambda:list(csv.reader(io.StringIO('a,b,"c\nd",e""f\n\n"x""y", z\n')))); T(lambda:list(csv.DictReader(["a,b","1,2,3","4"]))); T(lambda:list(csv.reader(["a;'b;c'"],delimiter=";",quotechar="'")))
o=io.StringIO(newline=""); d=csv.DictWriter(o,["a","b"],quoting=csv.QUOTE_NONNUMERIC); d.writeheader(); d.writerow({"a":1,"b":"z"}); T(o.getvalue); T(lambda:d.writerow({"c":1})); T(lambda:list(csv.reader(["1,'a'"],quoting=csv.QUOTE_NONNUMERIC,quotechar="'")))
a=array.array("i",[1,2,3]); a.append(4); T(lambda:a); T(lambda:a[1:3]); T(lambda:a.tobytes()); T(lambda:array.array("b",[200])); T(lambda:array.array("d",[1,2])); T(lambda:a+a==a*2); T(lambda:array.array("u","héy")); a.byteswap(); T(lambda:a); T(lambda:array.array("H",b"\1\2\3")); T(lambda:a.append("x"))
print(calendar.month(2024,2)); print(calendar.calendar(2025)); T(lambda:calendar.monthrange(2023,2)); T(lambda:calendar.monthcalendar(2024,9)); T(lambda:calendar.timegm((2024,2,29,1,2,3))); T(lambda:calendar.monthrange(1,13)); T(lambda:calendar.weekday(2024,2,29)); T(lambda:(calendar.leapdays(1900,2025),calendar.isleap(1900)))
@dataclasses.dataclass
class P:
    name: str
    vals: list
    sub: object=None
big={"key%d"%i:list(range(i*4)) for i in range(8)}
for x in [big, [big]*2, list(range(100)), "word "*40, {"t":"word "*40}, ("a"*50,"b"*50), {1:{2:{3:"x"*70}}}, set(range(50)), P("n",["abcdefgh"]*12,P("m",[])), collections.OrderedDict(big), collections.Counter("abracadabra"*3),
  collections.defaultdict(list,big), collections.deque(range(40)), [(1,)], b"0123456789"*12, types.SimpleNamespace(a=1,b="z"*80), "line one\nline two\n"*5, [], {"b":1,"a":[1,2]}, frozenset(range(30)), {"x":("q"*80,)}]:
    pprint.pprint(x); print("~"); pprint.pprint(x,width=30,indent=2,compact=True); print("~~")
pprint.pp({"b":1,"a":2}); pprint.pprint([[[1,[2]]]],depth=2); l=[1]; l.append(l); print(pprint.pformat(l)[:20]); pprint.pprint(1234567,underscore_numbers=True); pprint.pprint({1:"a","b":2,None:3})
print(timeit.timeit("x=1",number=10)>=0, gc.isenabled(), gc.collect()>=0, type(platform.system()))
