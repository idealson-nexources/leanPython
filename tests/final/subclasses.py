"""What functions in C call on subclasses of the built-in types that redefine methods: run it with both interpreters, PYTHONHASHSEED=0, and compare the output."""
import json, collections, sys
log = []
class L(list):
    def __iter__(s): log.append("iter"); return iter([7, 8])
    def __len__(s): log.append("len"); return 2
    def __getitem__(s, i): log.append("get"); return [7, 8][i]
class T(tuple):
    def __iter__(s): log.append("iter"); return iter([7, 8])
    def __len__(s): log.append("len"); return 2
    def __getitem__(s, i): log.append("get"); return [7, 8][i]
class D(dict):
    def __iter__(s): log.append("iter"); return iter(["k"])
    def keys(s): log.append("keys"); return ["k"]
    def items(s): log.append("items"); return [("k", 9)]
    def values(s): log.append("values"); return [9]
    def __len__(s): log.append("len"); return 1
    def __getitem__(s, k): log.append("get"); return 9
class S(set):
    def __iter__(s): log.append("iter"); return iter([7, 8])
    def __len__(s): log.append("len"); return 2
    def __contains__(s, x): log.append("in"); return True
class SL(list):
    def __iter__(s): log.append("iter"); return iter(["p", "q"])
    def __len__(s): log.append("len"); return 2
class St(str):
    def __str__(s): log.append("str"); return "STR"
    def __iter__(s): log.append("iter"); return iter("zz")
    def __len__(s): log.append("len"); return 2
class I(int):
    def __int__(s): log.append("int"); return 77
    def __index__(s): log.append("index"); return 77
    def __repr__(s): log.append("repr"); return "I!"
class F(float):
    def __float__(s): log.append("float"); return 7.5
    def __repr__(s): log.append("repr"); return "F!"
class B(bytes):
    def __bytes__(s): log.append("bytes"); return b"zz"
    def __iter__(s): log.append("iter"); return iter([1])
    def __len__(s): log.append("len"); return 1
def f(*a, **k): return a, k
exprs = """json.dumps(X)|json.dumps(X,indent=1)|json.dumps({'a':X})|list(X)|tuple(X)|set(X)|frozenset(X)|sorted(X)|f(*X)|[*X]|(*X,)|{*X}|[].extend(X)|[1]+X|X+[1]|[1]+list(X)|(1,)+X|X+(1,)|X*2|'%s %s'%X|'%s'%(X,)|','.join(X)|b','.join(X)|sum(X)|min(X)|max(X)|any(X)|all(X)|dict.fromkeys(X)|collections.Counter(X)|collections.deque(X)|bytes(X)|bytearray(X)|repr(X)|str(X)|X==[1]|X==(1,)|bool(X)|len(X)|reversed(X)|list(reversed(X))|enumerate(X).__next__()|list(zip(X,X))|list(map(str,X))|X.copy()|X[:]|X[0:1]|isinstance(1,X)|'a'.startswith(X)|dict(X)|dict([X])|{**X}|f(**X)|{}|X\
|{}.update(X)|{}|dict(a=1).update(X)|exec('0',X)|type('q',(),X)|type('q',X,{})|'%(k)s'%X|'{k}'.format(**X)|'{0}'.format(*X)|'{0[0]}'.format(X)|{1}.union(X)|{1}.update(X)|{1}|X|{1}&X|{1}-X|{1}^X|{1}<=X|{1}.issubset(X)|{1}.isdisjoint(X)|1 in X|X.index(1)|X.count(1)|hash(X)|slice(X)|range(X)|[1]*X|int(X)|float(X)|complex(X)|round(X)|'%d'%X|'%s'%X|'%f'%X|'%x'%X|format(X)|f'{X}'|f'{X!r}'|chr(X)|bytes(X)|hex(X)|[0]*3|X.__reduce_ex__(2)|pickle.dumps(X)|copy.copy(X)|copy.deepcopy(X)|marshal.dumps(X)|struct.pack('i',X)|struct.pack('d',X)|math.sqrt(X)|math.fsum(X)|math.prod(X)|math.dist(X,X)|math.hypot(*X)|math.gcd(*X)|operator.itemgetter(*X)|operator.index(X)|heapq.heapify(X)|heapq.nlargest(1,X)|bisect.bisect(X,1)|array.array('i',X)|array.array('i').fromlist(X)|array.array('i').extend(X)|itertools.chain(*X)|list(itertools.chain.from_iterable([X]))|list(itertools.product(X,X))|list(itertools.permutations(X))|list(itertools.combinations(X,1))|list(itertools.cycle(X).__next__() for _ in 'a')|list(itertools.islice(X,2))|functools.reduce(max,X)|statistics.mean(X)|io.StringIO().writelines(X)|io.StringIO(X).read()|io.StringIO().write(X)|csv.writer(io.StringIO()).writerow(X)|w(X)|collections.OrderedDict(X)|collections.defaultdict(int,X)|collections.ChainMap(X)['k']|os.path.join(X)|os.path.join(*X)|re.match('a',X)|re.sub('a',X,'a')|re.escape(X)|int(X,16)|eval(X)|compile(X,'f','eval')|ast.literal_eval(X)|sqlite3.connect(':memory:').execute('select ?,?',X).fetchall()|sqlite3.connect(':memory:').execute('select :k',X).fetchall()|sqlite3.connect(':memory:').execute('select ?',(X,)).fetchall()|datetime.date(X,1,1)|datetime.timedelta(X)|time.gmtime(X)|time.mktime(X)|time.strftime('%Y',X)|random.choice(X)|random.sample(X,1)|random.Random(X).random()|zlib.crc32(X)|binascii.hexlify(X)|hashlib.md5(X).hexdigest()|codecs.encode(X,'utf-8')|X.encode()|X.upper()|X.join(['a','b'])|'a'+X|X+'a'|X%()|'a'.replace('a',X)|'a'.split(X)|'a'.translate(X)|'a'.translate({97:X})|str.maketrans(X)|'a'.strip(X)|decimal.Decimal(X)|fractions.Fraction(X)|types.MappingProxyType(X)['k']|types.SimpleNamespace(**X)|types.CodeType|string.Template('$k').substitute(X)|select.select(X,[],[],0)|os.execvp|subprocess.list2cmdline(X)|print(X)|print(*X)|getattr(X,'a',0)|setattr(f,X,1)|globals().get(X)|type(X)(X)|match(X)|unpack(X)|star(X)|dele(X)|xml.etree.ElementTree.Element('a',X).attrib|contextvars.ContextVar(X).name|os.stat(X)|open(X)|socket.gethostbyname(X)|weakref.WeakSet(X)|collections.UserList(X)|collections.UserDict(X)|abs(X)|divmod(X,2)|pow(X,2)|X+1|-X|+X|~X|X<<1|1<<X|bin(X)|oct(X)|X.is_integer()|X.hex()|X.bit_length()|X.to_bytes(2,'big')|[1,2,3][X]|'abc'[X:]|time.sleep|str(X,'ascii')|X.decode()|memoryview(X).tolist()|base64.b64encode(X)|int.from_bytes(X,'big')|b'a'+X|X+b'a'|b'a'.join([X,X])|b'a'.replace(b'a',X)|b'%s'%X|b'%b'%X|json.dumps({X:1})|json.dumps([X])|json.loads(X)|ascii(X)"""
import pickle, copy, marshal, struct, math, operator, heapq, bisect, array, itertools, functools, statistics, io, csv, os, re, ast, sqlite3, datetime, time, random, zlib, binascii, hashlib, codecs, decimal, fractions, types, string, select, subprocess, xml.etree.ElementTree, contextvars, socket, weakref, base64
def w(X): o = io.StringIO(); csv.writer(o).writerow(X); return o.getvalue()
def match(X):
    match X:
        case [a, b]: return a, b
        case {"k": v}: return v
        case str(x) | int(x): return type(x).__name__
def unpack(X): a, b = X; return a, b
def star(X): a, *b = X; return a, b
def dele(X):
    X[0:1] = X; del X[0]; return list.__repr__(X) if isinstance(X, list) else 0
exprs = [e for e in re.split(r"(?<!\{\})(?<!\{1\})\|(?=[^ ])", exprs) if e]
make = {"L": lambda: L([1]), "L0": lambda: L(), "SL": lambda: SL(["a"]), "T": lambda: T((1,)), "D": lambda: D(a=1), "S": lambda: S({1}), "St": lambda: St("abc"), "I": lambda: I(5), "F": lambda: F(5.25), "B": lambda: B(b"ab")}
sys.set_int_max_str_digits(0)
for n, m in make.items():
    for e in exprs:
        X = m(); log.clear()
        try: r = eval(e, {**globals(), "X": X}); r = re.sub("0x[0-9a-f]+", "0x", f"{type(r).__name__} {ascii(r) if type(r) not in make else type(r).__mro__[1].__repr__(r)}")[:150]
        except Exception as x: r = f"{type(x).__name__} {x}"[:120]
        l = log[:]; print(n, "|", e, "=>", r, "" if "-l" in sys.argv else l[:9])
