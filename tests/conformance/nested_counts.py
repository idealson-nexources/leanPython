# How deep values may be nested: C code has a count of its own, 10,000 calls, whatever sys.setrecursionlimit says of Python functions.
import ast, collections, ctypes, functools, json, pickle, sys, threading, types

def nest(f, x, n):
    for _ in range(n): x = f(x)
    return x

def result(use, *a):
    try: r = use(*a)
    except (RecursionError, MemoryError, TypeError) as e: return f"{type(e).__name__}: {e}"
    return f"{type(r).__name__} of {len(r)}" if isinstance(r, (str, bytes)) else type(r).__name__ if isinstance(r, (list, ast.AST)) else r

kinds = dict(
    list=lambda x: [x], tuple=lambda x: (x,), dict=lambda x: {1: x}, set=lambda x: frozenset([x]), proxy=types.MappingProxyType,
    proxy_dict=lambda x: types.MappingProxyType({1: x}), slice=lambda x: slice(x), values=lambda x: {1: x}.values(), items=lambda x: {1: x}.items(), deque=lambda x: collections.deque([x]),
    ordered=lambda x: collections.OrderedDict([(1, x)]), namespace=lambda x: types.SimpleNamespace(a=x), error=lambda x: ValueError(x), partial=lambda x: functools.partial(int, x),
    default=lambda x: collections.defaultdict(None, {1: x}))
def depths(name): return (1100, 3000, 4500) if name in ("items", "proxy_dict") else (1100, 4500, 5500, 9500, 10500)
for name, f in kinds.items():
    for n in depths(name):
        r = result(repr, nest(f, {}, n) if name == "proxy" else nest(f, 1, n))
        # which of the calls is one too many depends on the number of those that wait
        print("repr", name, n, r.split(":")[0] if name == "ordered" else r)
for name in "error", "proxy": print("str", name, *[result(str, nest(kinds[name], {}, n)) for n in (1100, 9500, 10500)])
kinds.update(alias=lambda x: types.GenericAlias(list, x), cell=types.CellType)
for name in "list", "tuple", "dict", "set", "slice", "deque", "ordered", "namespace", "values", "proxy", "proxy_dict", "alias", "cell":
    f, start = kinds[name], {} if name == "proxy" else 1
    for n in depths(name): print("eq", name, n, result(lambda: nest(f, start, n) == nest(f, start, n)), *[result(lambda: nest(f, start, n) != nest(f, 2, n))] if name in ("list", "slice", "set", "values") else [])
for name in "list", "tuple": print("lt", name, *[result(lambda: nest(kinds[name], 1, n) < nest(kinds[name], 2, n)) for n in (1100, 1700, 10500)])

for n in 1100, 9500, 10500:
    t = nest(lambda x: (x,), int, n)
    print("isinstance", n, result(isinstance, 1, t), result(isinstance, "", t), result(issubclass, int, t), result(issubclass, str, t))
    print("json", n, result(json.dumps, nest(lambda x: [x], 1, n)), result(json.dumps, nest(lambda x: {"a": x}, 1, n)), result(json.loads, "[" * n + "]" * n), sep=" | ")
for n in 1100, 4500, 5500, 9500, 10500:
    print("pickle", n, *[result(pickle.dumps, nest(kinds[k], 1, n)) for k in ("list", "tuple", "dict", "set")], sep=" | ")
    at = dict(lineno=1, col_offset=0)
    print("ast", n, result(lambda: type(compile(ast.Expression(nest(lambda x: ast.UnaryOp(ast.Not(), x, **at), ast.Constant(1, **at), n)), "f", "eval")).__name__))
def leaves(n): return nest(lambda x: ExceptionGroup("g", [x]), ValueError(1), n)
for n in 900, 9500, 10500: print("split", n, result(lambda: type(leaves(n).split(TypeError)).__name__))

# the limit of Python functions is another one
class Deep:
    def __init__(self, x): self.x = x
    def __repr__(self): return repr(self.x)
    def __eq__(self, other): return self.x == other.x
sys.setrecursionlimit(150)
print("low limit", result(repr, nest(kinds["list"], 1, 3000)), result(lambda: nest(kinds["list"], 1, 3000) == nest(kinds["list"], 1, 3000)))
print("functions", result(repr, nest(Deep, 1, 100)), result(repr, nest(Deep, 1, 200)), sep=" | ")
print("functions", result(lambda: nest(Deep, 1, 100) == nest(Deep, 1, 100)), result(lambda: nest(Deep, 1, 200) == nest(Deep, 1, 200)), sep=" | ")
sys.setrecursionlimit(1000)

# a class that is its own __call__, a comparison without end
class Own: pass
Own.__call__ = Own()
print("call", result(Own()))
a = []; a.append(a); b = []; b.append(b)
print("endless", result(lambda: a == b))

# threads whose stack is short, made by C: a result or RecursionError
def small(size, work):
    t = threading.Thread(target=int); t.start(); t.join()
    f = ctypes.CFUNCTYPE(ctypes.c_void_p, ctypes.c_void_p)(lambda _: work()); C = ctypes.CDLL(None)
    attr, thread = (ctypes.c_size_t * 8)(), ctypes.c_ulong()
    C.pthread_attr_init(attr); C.pthread_attr_setstacksize(attr, ctypes.c_size_t(size))
    C.pthread_create(ctypes.byref(thread), attr, f, None); C.pthread_join(thread, None)
for size, n in (262144, 200), (262144, 3000), (1 << 20, 1000), (1 << 20, 20000), (1 << 20, 100000):
    def work():
        t = nest(lambda x: (x,), int, n)
        for check in (lambda: isinstance("", t)), (lambda: issubclass(str, t)):
            try: r = check()
            except RecursionError: r = "RecursionError"
            print("thread", size, n, r if n <= 1000 else "ends", flush=True)
    small(size, work)
# the same object twice: nothing to go down into
for name, f in dict(list=lambda x: [x], tuple=lambda x: (x,), dict=lambda x: {1: x}, frozenset=lambda x: frozenset([x])).items():
    x = nest(f, 1, 9000 if name == "frozenset" else 100000)
    print("itself", name, x == x, [x] == [x], (x, 1) != (x, 1))
