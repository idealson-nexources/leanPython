# What a call takes is given back when it ends, whatever its end: a thread may have 10,000 calls of C in progress, and 1,000 of Python.
#   given_back.py [turns]
import asyncio, ctypes, gc, json, os, re, sqlite3, subprocess, sys, threading, weakref
sys.unraisablehook = lambda u: None

def nested(n):
    x = 1
    for _ in range(n): x = [x]
    return x
def works(n):
    try: return nested(n) == nested(n)
    except RecursionError: return False
known = {}
def levels(place):
    low, high = known.get(place, 0), 10001
    if not works(low): low, high = 0, low
    elif not works(low + 1): return low
    while high - low > 1:
        n = (low + high) // 2
        if works(n): low = n
        else: high = n
    known[place] = low
    return low
def functions(n=0):
    try: return functions(n + 1)
    except RecursionError: return n
def room(place): return levels(place), functions()
async def aroom(): return room(2)
def rooms():
    out = [room(0), next(room(1) for _ in "a"), asyncio.run(aroom())]
    t = threading.Thread(target=lambda: out.append(room(3))); t.start(); t.join()
    return out
def memory():
    gc.collect()
    if sys.platform == "darwin": return int(subprocess.check_output(["ps", "-o", "rss=", "-p", str(os.getpid())])) / 1024
    with open("/proc/self/statm") as f: return int(f.read().split()[1]) / 256
def attempt(f, *a):
    try: return f(*a)
    except BaseException as e: return type(e).__name__
N = int(sys.argv[1]) if len(sys.argv) > 1 else 1500
def check(name, turn, part=1):
    n = max(N // part, 2)
    for _ in range(20 if part < 100 else 1): turn()
    rooms(); before = rooms()
    for _ in range(n // 2): turn()
    half = memory()
    for _ in range(n // 2): turn()
    grown = memory() - half; after = rooms()
    print(name, "same" if before == after else f"before {before} after {after}", *[] if grown < 8 else [f"{grown:.0f} MB more"], flush=True)

# generators
def gen():
    try: yield 1; yield 2
    finally: pass
def stubborn():
    try: yield 1
    except (KeyError, GeneratorExit): yield 2
def inner(n):
    if n: yield from inner(n - 1)
    else: yield 1; raise KeyError
def part(f): g = gen(); next(g); return f(g)
def cycle(): g = gen(); next(g); l = [g]; l.append(l)
check("generator, to its end", lambda: list(gen()))
check("generator, close", lambda: part(lambda g: g.close()))
check("generator, throw", lambda: part(lambda g: attempt(g.throw, KeyError)))
check("generator, dropped", lambda: part(lambda g: None))
check("generator, in a cycle", cycle)
check("generator, refuses to end", lambda: next(stubborn()))
check("generator, close refused", lambda: (lambda g: (next(g), attempt(g.close)))(stubborn()))
check("generators, nested", lambda: attempt(list, inner(20)), 5)
check("generator, read by C", lambda: (sum(gen()), sorted(gen()), dict.fromkeys(gen()), next(map(str, gen())), attempt(max, inner(1))))

# coroutines
async def co(): return 1
async def bad(): raise KeyError
async def waits(): await asyncio.sleep(0)
def run(c):
    try: c.send(None)
    except StopIteration as e: return e.value
class Ready:
    def __await__(self): yield 1; return 2
async def awaits(): return await Ready()
def left(): c = awaits(); c.send(None)
def thrown(): c = awaits(); c.send(None); assert attempt(c.throw, KeyError) == "KeyError"
async def agen():
    try: yield 1; yield 2
    finally: await asyncio.sleep(0)
async def tasks():
    for _ in range(N // 4):
        await asyncio.create_task(co())
        t = asyncio.create_task(waits()); await asyncio.sleep(0); t.cancel()
        await asyncio.gather(bad(), t, return_exceptions=True)
        async for _ in agen(): break
check("coroutine", lambda: run(co()))
check("coroutine, exception", lambda: attempt(run, bad()))
check("coroutine, left", left)
check("coroutine, throw", thrown)
check("tasks", lambda: asyncio.run(tasks()), N)

# functions that C calls
C = ctypes.CDLL(None)
Compare = ctypes.CFUNCTYPE(ctypes.c_int, ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int))
less = Compare(lambda a, b: a[0] - b[0])
fails = Compare(lambda a, b: 1 // 0)
ints = ctypes.c_int * 3
def again(a, b): C.qsort(ints(3, 2, 1), 3, 4, less); return a[0] - b[0]
twice = Compare(again)
def made(): f = Compare(lambda a, b: 0); C.qsort(ints(1, 2, 3), 3, 4, f)
check("ctypes", lambda: C.qsort(ints(3, 1, 2), 3, 4, less))
check("ctypes, exception", lambda: C.qsort(ints(3, 1, 2), 3, 4, fails))
check("ctypes, one in another", lambda: C.qsort(ints(3, 1, 2), 3, 4, twice), 2)
check("ctypes, new function", made)
API = ctypes.pythonapi
API.PyObject_CallNoArgs.restype = ctypes.py_object; API.PyObject_CallNoArgs.argtypes = [ctypes.py_object]
API.PyObject_Repr.restype = ctypes.py_object; API.PyObject_Repr.argtypes = [ctypes.py_object]
class Bad:
    def __repr__(self): raise KeyError
check("C API", lambda: (API.PyObject_CallNoArgs(int), API.PyObject_Repr([1])))
check("C API, exception", lambda: (attempt(API.PyObject_CallNoArgs, lambda: 1 / 0), attempt(API.PyObject_Repr, [Bad()])))

db = sqlite3.connect(":memory:", isolation_level=None)
db.execute("create table t(a)"); db.executemany("insert into t values(?)", [(i,) for i in range(5)])
class Total:
    def __init__(self): self.n = 0
    def step(self, x): self.n += x
    def finalize(self): return self.n
class BadStep(Total):
    def step(self, x): raise KeyError
db.create_function("f", 1, lambda x: x + 1); db.create_function("bad", 1, lambda x: 1 // 0)
db.create_aggregate("total_", 1, Total); db.create_aggregate("badstep", 1, BadStep)
db.create_collation("back", lambda a, b: (a < b) - (a > b))
def q(s): return db.execute(s).fetchall()
def half(): c = db.execute("select f(a) from t"); next(c)
check("sqlite3, function", lambda: q("select f(a) from t"))
check("sqlite3, exception", lambda: attempt(q, "select bad(a) from t"))
check("sqlite3, aggregate", lambda: (q("select total_(a) from t"), attempt(q, "select badstep(a) from t")))
check("sqlite3, collation", lambda: q("select a from t order by cast(a as text) collate back"))
check("sqlite3, left", half)
db.set_progress_handler(lambda: 0, 1); db.set_authorizer(lambda *a: sqlite3.SQLITE_OK); db.set_trace_callback(lambda s: None)
check("sqlite3, handlers", lambda: q("select a from t"))
db.set_progress_handler(lambda: 1, 1); db.set_trace_callback(None)
check("sqlite3, interrupted", lambda: attempt(q, "select a from t"))

# functions that built-in ones call, and their exceptions
class Odd:
    def __eq__(self, other): raise KeyError
    def __hash__(self): return 1
    def __lt__(self, other): raise KeyError
    def __instancecheck__(self, c): raise KeyError
    def __del__(self): raise KeyError
check("comparison", lambda: (attempt(lambda: [Odd()] == [Odd()]), attempt(lambda: {Odd(): 1, Odd(): 2}), attempt(sorted, [Odd(), Odd()])))
check("isinstance", lambda: attempt(isinstance, 1, (str, (str, Odd()))))
check("repr", lambda: attempt(repr, [(Bad(),)]))
check("json", lambda: (attempt(json.dumps, [[Bad()]]), attempt(json.loads, "[[[1")))
check("re", lambda: (re.sub("a", lambda m: "b", "aaa"), attempt(re.sub, "a", lambda m: 1 / 0, "aaa")))
check("weak reference", lambda: weakref.ref(type("A", (), {})(), lambda r: 1 / 0), 3)
check("too deep", lambda: (attempt(repr, nested(20000)), attempt(functions), attempt(lambda f: f(f), lambda f: f(f))), 300)
