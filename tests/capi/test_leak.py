# Containers made, filled and given up in all the ways there are, by C and by Python: the memory in use must not grow. Two counts are looked at, the bytes
# that malloc() gave and the blocks of the interpreter: a table that doubles makes one of them grow once, a loss makes it grow each time.
import array, builtins, collections, ctypes, gc, os, re, subprocess, sys, types, weakref
import leak


class Thing: pass
class Holder: pass
def cell(v): return (lambda: v).__closure__[0]


values = ["list", "empty list", "dict", "set", "bytearray", "bytes", "text", "tuple", "instance", "C function", "class", "iterator", "memoryview", "float", "big int",
          "written text"]
def python_value(k):
    x = 100000 + len(values)
    match k:
        case 0: return [x]
        case 1: return []
        case 2: return {"a": x}
        case 3: return {x}
        case 4: return bytearray(b"0123456789")
        case 5: return b"0123456789" + bytes([x & 7])
        case 6: return "text %d" % x
        case 7: return x,
        case 8: t = Thing(); t.a = x; return t
        case 9: return lambda: x
        case 10: return Thing
        case 11: return iter([])
        case 12: return memoryview(b"0123456789")
        case 13: return x / 7
        case 14: return x << 60
        case 15: return "%d text" % x


# with what `leak.boxed` needs to make one
boxes = [("dict", None), ("dict, key", None), ("list", None), ("list, append", None), ("tuple", None), ("set", None), ("frozenset", None), ("instance", Holder),
         ("class", Holder), ("module", None), ("cell", None), ("exception", None), ("mappingproxy", None), ("deque", collections.deque),
         ("dict, known hash", None)]
def python_box(k, v):
    match k:
        case 0 | 1 | 14: return {"t": v}
        case 2: return [v]
        case 3: o = []; o.append(v); return o
        case 4: return v,
        case 5: return {v}
        case 6: return frozenset([v])
        case 7: o = Holder(); o.t = v; return o
        case 8: Holder.t = v; return Holder
        case 9: o = types.ModuleType("box"); o.t = v; return o
        case 10: return cell(v)
        case 11: return ValueError(v)
        case 12: return types.MappingProxyType({"t": v})
        case 13: return collections.deque([v])
def python_store(o, v):
    match o:
        case dict(): o["t"] = v
        case list() | collections.deque(): o.append(v)
        case set(): o.add(v)
        case types.CellType(): o.cell_contents = v
        case ValueError(): o.args = v,
        case _: o.t = v


def growth(f, n):
    """Bytes of C and blocks of the interpreter that stay after five times `n` rounds."""
    gc.collect(); a, b = leak.used(), sys.getallocatedblocks()
    for _ in range(5):
        last = []
        for i in range(n):
            f()
            # at the addresses that were free again: a table by address that forgets nothing would have the same line each time otherwise
            last.append((bytearray(9), {i: 1}, [i], {i}, Thing()))
        last = None
    gc.collect(); return leak.used() - a, sys.getallocatedblocks() - b
def loses(f, n):
    for _ in range(4): f()
    # 8 bytes or two thirds of a block for each round, four times one after the other: the counts go up and down by less than that
    return all(c >= n * 40 or b * 3 >= n * 10 for c, b in (growth(f, n) for _ in range(4)))


hashed = {5, 6}
unhashable = {0, 1, 2, 3, 4}
fixed = {4, 6, 12}
def cases(k, ks):
    """The ways to make a box of this kind that holds a value, for each of the values `ks`: its name and a function."""
    arg = boxes[k][1]
    ks = [v for v in ks if not (k in hashed and v in unhashable)]
    def each(f):
        def run():
            for v in ks: f(v)
        return run
    makers = {"C": leak.make, "Python": lambda v, c: python_value(v)}
    packers = {"C": lambda v: leak.boxed(k, arg, v), "Python": lambda v: python_box(k, v)}
    yield "made and ended by C", each(lambda v: leak.both(k, arg, v, Thing, 0))
    yield "made by C, ended by Python", each(lambda v: leak.both(k, arg, v, Thing, 1))
    for m, make in makers.items():
        for p, pack in packers.items():
            who = f"value of {m}, box of {p}, "
            yield who + "ended by Python", each(lambda v: pack(make(v, Thing)))
            yield who + "ended by C", each(lambda v: leak.drop([pack(make(v, Thing))]))
            yield who + "ended by a collection", each(lambda v: ring(pack(make(v, Thing))))
            if k not in fixed:
                for s, store in ("C", leak.store), ("Python", python_store):
                    def again(v):
                        o = pack(make(v, Thing)); store(o, make(v, Thing)); store(o, make(v, Thing))
                    yield who + f"changed by {s}", each(again)
def ring(o):
    h = Holder(); h.me = h; h.o = o


class Names(dict):
    def __getitem__(self, k): return dict.__getitem__(self, k)
class Space(collections.UserDict): pass
code = compile("x = 1; y = x; f = lambda: x", "code", "exec")
def views(): memoryview(bytearray(40)); memoryview(array.array("i", [1, 2]))
def buffer(): leak.store([], memoryview(bytearray(40)))
def search(): re.search(b"c", bytearray(b"abc"))
def names(): exec(code, Names())
def space(): exec(code, {}, Space())
def builtin(): exec(code, {"__builtins__": Names(vars(builtins))})
def weak(): weakref.ref(Thing(), id)
def pointer(): ctypes.addressof(ctypes.c_int.from_buffer(bytearray(8)))
# what has its address for as long as it lives
class Slot: __slots__ = "a"
def class_id(): id(type("K", (), {}))
def error_id(): c = type("E", (ValueError,), {}); id(c); repr(c(1))
def function(): f = [].append; leak.store([], f); leak.store([], f)
def of_c(): f = leak.make(9, Thing); leak.store([], f); leak.store([f], f)
def descriptor(): leak.store([], str.upper); leak.store([], property(id)); leak.store([], vars(Slot)["a"])
def module():
    m = sys.modules["m"] = types.ModuleType("m"); m.a = [1]
    leak.store([], m); leak.store(m, [2]); del sys.modules["m"]
others = [views, buffer, search, names, space, builtin, weak, pointer, class_id, error_id, function, of_c, descriptor, module]


def main(n, kinds, ks):
    bad = 0
    for k in kinds:
        for name, f in cases(k, ks):
            if loses(f, n):
                for v in ks:
                    for one, f in cases(k, [v]):
                        if one == name and loses(f, n): print(f"{boxes[k][0]} that holds {values[v]}: {name}:", *growth(f, n), "in", 5 * n, "rounds"); bad += 1
    print(bad, "ways lose memory")


if len(sys.argv) > 1:
    for k in range(len(boxes)):
        for _, f in cases(k, range(len(values))): f(); f(); gc.collect()
    for f in others: f(); f(); gc.collect()
    print("checked")
else:
    print("a loss is seen:", loses(leak.lose, 60), loses(lambda: None, 60))
    main(25, range(len(boxes)), range(len(values)))
    # a table may wait before it forgets
    print("others that lose memory:", [f.__name__ for f in others if loses(f, 400)])
    # each collection is compared with a full search there, and the blocks that sleep are counted
    r = subprocess.run([sys.executable, __file__, "again"], env={**os.environ, "LEANPYTHON_GCCHECK": "1"}, capture_output=True, text=True)
    print(r.returncode, r.stdout + r.stderr)
