# What the built-in containers ask an instance of a subclass, for `__reduce__`, `repr`, `copy`, `*` and the operators of sets: its `__iter__`, `items`, `__getstate__`…
import collections, copy, itertools, array
log = []
def L(x): log.append(x)
class It:
    def __iter__(self): L("iter"); return iter(sorted(super().__iter__(), reverse=True))
class GS:
    def __getstate__(self): L("getstate"); return "state"
class Items:
    def items(self): L("items"); return [("a", 1)]
    def keys(self): L("keys"); return ["a"]
    def __getitem__(self, k): L("getitem"); return super().__getitem__(k)
def show(n, f):
    log.clear()
    try: r = f()
    except Exception as e: r = f"{type(e).__name__}: {e}"
    print(n, "->", r, log)
def red(x, *a):
    r = x.__reduce_ex__(*a) if a else x.__reduce__()
    if isinstance(r, str): return r
    return tuple(getattr(i, "__name__", i) if isinstance(i, type) or callable(i) and not hasattr(i, "__next__") else list(i) if hasattr(i, "__next__") else i for i in r)
class S(It, set): pass
class F(It, frozenset): pass
class S2(It, GS, set): pass
class F2(GS, frozenset): pass
class SS(set): __slots__ = ("p",)
class DQ(It, collections.deque): pass
class DQ2(It, GS, collections.deque): pass
class LI(It, GS, list): pass
class TU(It, GS, tuple): pass
class BA(It, GS, bytearray): pass
class DI(Items, It, GS, dict): pass
class DD(Items, It, GS, collections.defaultdict): pass
class OD(Items, It, GS, collections.OrderedDict): pass
class AR(It, GS, array.array):
    def tolist(self): L("tolist"); return [9]
xs = [2, 4, 9, 42]
objs = [("S", S(xs)), ("F", F(xs)), ("S2", S2(xs)), ("F2", F2([1])), ("DQ", DQ(xs)), ("DQm", DQ(xs, 3)), ("DQ2", DQ2(xs)), ("LI", LI(xs)), ("TU", TU(xs)), ("BA", BA(b"abc")),
        ("DI", DI(a=1, b=2)), ("DD", DD(int, a=1, b=2)), ("OD", OD(a=1, b=2)), ("AR", AR("i", xs))]
ss = SS([1]); ss.p = 5; objs.append(("SS", ss))
sd = S([1]); sd.q = 7; objs.append(("Sdict", sd))
for n, o in objs:
    show(n + " reduce", lambda: red(o))
    for p in 0, 2, 3, 4: show(f"{n} reduce_ex {p}", lambda: red(o, p))
    show(n + " repr", lambda: repr(o))
    if hasattr(o, "copy"): show(n + " copy", lambda: (lambda c: (type(c).__name__, len(c)))(o.copy()))
    show(n + " copy.copy", lambda: (lambda c: (type(c).__name__, len(c)))(copy.copy(o)))
    show(n + " list", lambda: list(o))
    show(n + " tuple", lambda: tuple(o))
    show(n + " same type", lambda: len(type(o).__mro__[-2](o)) if type(o).__mro__[-2] is not collections.defaultdict else 0)
    show(n + " * 2", lambda: (o * 2))
    show(n + " * 3", lambda: len(o * 3))
for n, mk in ("DQ", lambda: DQ(xs)), ("DQ1", lambda: DQ([5])), ("DQm", lambda: DQ(xs, 6)), ("DQ0", lambda: DQ()):
    for k in -1, 0, 1, 2, 5:
        def f():
            d = mk(); log.clear(); d *= k; return d.maxlen, len(d), list(itertools.islice(collections.deque.__iter__(d), 20))
        show(f"{n} *= {k}", f)
    show(n + " + same", lambda: len(mk() + mk()))
    show(n + " extend self", lambda: (lambda d: (d.extend(d), list(collections.deque.__iter__(d))))(mk()))
    show(n + " extendleft self", lambda: (lambda d: (d.extendleft(d), list(collections.deque.__iter__(d))))(mk()))
# with set operands that have their own order
for op in "__or__ __and__ __sub__ __xor__ __ror__ __rsub__ union intersection difference symmetric_difference isdisjoint issubset issuperset update intersection_update difference_update symmetric_difference_update".split():
    show("S " + op, lambda: (lambda r: sorted(set.__iter__(r)) if isinstance(r, set) else r)(getattr(S(xs), op)(S([4, 9, 5]))))
    if hasattr(set, op): show("set " + op, lambda: getattr({4, 7}, op)(S([4, 9, 5])))
    if op.startswith("update"): continue
class Bad(set):
    def __iter__(self): raise ZeroDivisionError("no iteration")
class Bad2(set):
    __iter__ = None
class NoState(set):
    __getstate__ = None
for c in Bad, Bad2, NoState:
    b = c([1]); show(c.__name__ + " reduce", lambda: red(b)); show(c.__name__ + " repr", lambda: repr(b)); show(c.__name__ + " copy", lambda: type(b.copy()).__name__)
class Len(It, set):
    def __len__(self): L("len"); return 0
b = Len([1, 2]); show("Len repr", lambda: repr(b)); show("Len reduce", lambda: red(b)); show("Len bool", lambda: bool(b))
