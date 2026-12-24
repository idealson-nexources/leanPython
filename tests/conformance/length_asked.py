# Which functions ask an object how many items it has, and when: after its iterator is there. Programs count on it (the iterator of a query
# may fill what its length reads), and an exception of the answer goes on.
import array
import collections
import io
import itertools
import math

log = []


class Q:
    def __iter__(self):
        log.append("iter")
        return iter([3, 1, 2])

    def __len__(self):
        log.append("len")
        return 3


class I:
    n = 0

    def __iter__(self):
        log.append("iter-it")
        return self

    def __length_hint__(self):
        log.append("hint-it")
        return 3

    def __next__(self):
        self.n += 1
        if self.n > 3:
            raise StopIteration
        return self.n


class H:
    def __iter__(self):
        log.append("iter")
        return I()

    def __length_hint__(self):
        log.append("hint")
        return 3


class S:
    # no __iter__: the built-in iterator asks for the length in its place
    def __getitem__(self, i):
        if i > 2:
            raise IndexError
        return i + 1

    def __len__(self):
        log.append("len")
        return 3


class L(list):
    def __iter__(self):
        log.append("iter")
        return super().__iter__()

    def __len__(self):
        log.append("len")
        return super().__len__()


class T(tuple):
    def __len__(self):
        log.append("len")
        return super().__len__()


def extend(q): x = [0]; x.extend(q); return x
def iadd(q): x = [0]; x += q; return x
def part(q): x = [0, 1]; x[0:1] = q; return x
def every(q): x = [0, 1, 2, 3, 4, 5]; x[::2] = q; return x
def bextend(q): x = bytearray(); x.extend(q); return x
def bpart(q): x = bytearray(b"ab"); x[:1] = q; return x
def aextend(q): x = array.array("b"); x.extend(q); return x
def unpack(q): a, b, c = q; return a
def unpack0(q): *a, = q; return a
def unpack1(q): a, *b = q; return b
def unpack2(q): a, *b, c = q; return b
def update(q): s = set(); s.update(q); return s
def dict_ior(q): d = {}; d |= [q, q]; return d


calls = dict(
    tuple=tuple, list=list, set=set, frozenset=frozenset, sorted=sorted, bytes=bytes, bytearray=bytearray, sum=sum, min=min, max=max, any=any, all=all,
    reversed=lambda q: list(reversed(q)), iter=lambda q: list(iter(q)), extend=extend, iadd=iadd, part=part, every=every, bextend=bextend, bpart=bpart,
    aextend=aextend, unpack=unpack, unpack0=unpack0, unpack1=unpack1, unpack2=unpack2, update=update,
    star=lambda q: [*q], stars=lambda q: [0, *q, *q], startuple=lambda q: (*q,), starset=lambda q: {*q}, call=lambda q: (lambda *a: a)(*q),
    call2=lambda q: (lambda *a: a)(0, *q), deque=collections.deque, dequemax=lambda q: collections.deque(q, 2), contains=lambda q: 1 in q,
    dict=lambda q: dict(q), pairs=lambda q: dict([q[:2] if isinstance(q, (list, tuple)) else q]), fromkeys=dict.fromkeys,
    join=lambda q: ",".join(q), bjoin=lambda q: b",".join(q), array=lambda q: array.array("b", q), counter=lambda q: dict(collections.Counter(q)),
    comprehension=lambda q: [x for x in q], zip=lambda q: list(zip(q, q)), map=lambda q: list(map(str, q)), enumerate=lambda q: list(enumerate(q)),
    writelines=lambda q: io.StringIO().writelines(q), isdisjoint=lambda q: {1}.isdisjoint(q), intersection=lambda q: {1}.intersection(q),
    issubset=lambda q: {1}.issubset(q), issuperset=lambda q: {1}.issuperset(q), difference=lambda q: {1}.difference(q), union=lambda q: {1}.union(q),
    product=lambda q: len(list(itertools.product(q, q))), combinations=lambda q: len(list(itertools.combinations(q, 2))),
    permutations=lambda q: len(list(itertools.permutations(q, 2))), starmap=lambda q: list(itertools.starmap(max, [q])),
    islice=lambda q: list(itertools.islice(q, 2)), chain=lambda q: list(itertools.chain(q, q)), fsum=math.fsum, dist=lambda q: math.dist(q, (1, 1, 1)),
)
for name, f in calls.items():
    for C in Q, H, S, L, T:
        q = C() if C not in (L, T) else C([3, 1, 2])
        log.clear()
        try:
            r = f(q)
        except Exception as e:
            r = f"{type(e).__name__}: {e}"
        print(name, C.__name__, *log, "->", r)


class Answers:
    def __init__(self, n):
        self.n = n

    def __iter__(self):
        return iter([1, 2])

    def answer(self):
        if isinstance(self.n, Exception):
            raise self.n
        return self.n


class Len(Answers):
    __len__ = Answers.answer


class Hint(Answers):
    __length_hint__ = Answers.answer


class Both(Hint):
    def __len__(self):
        raise TypeError("not known")


asked = {k: calls[k] for k in "list tuple sorted bytes bextend iadd extend star startuple call call2 product".split()}
for C in Len, Hint, Both:
    for n in ValueError("v"), TypeError("t"), -1, 0, 1000, 2**70, 2**63 - 1, 2**62, "a", None, 1.5, NotImplemented, True:
        out = {}
        for name, f in asked.items():
            try:
                f(C(n))
                r = "taken"
            except Exception as e:
                r = f"{type(e).__name__}: {e}"
            out.setdefault(r, []).append(name)
        print(C.__name__, repr(n), out)

# what gives the items sees the list grow
x = [1]
x += (len(x) for _ in range(3))
x.extend(len(x) for _ in range(3))
print(x)


def failing():
    yield 7
    raise KeyError("k")


try:
    x += failing()
except KeyError as e:
    print(repr(e), x)


class Keys:
    def keys(self):
        log.append("keys")
        return H()

    def __getitem__(self, k):
        log.append(k)
        return -k


for f in dict, lambda k: {**k}, lambda k: (lambda **kw: kw)(**{str(a): b for a, b in dict(k).items()}):
    log.clear()
    print(f(Keys()), *log)
