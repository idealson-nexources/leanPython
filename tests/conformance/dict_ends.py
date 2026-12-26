# the first and the last key taken again and again, in any order, against a list
import random, collections, functools, contextvars
rnd = random.Random(5)
def check(kind, n):
    d = kind(); l = []; new = 0
    od = kind is collections.OrderedDict
    for step in range(n):
        op = rnd.randrange(12)
        if op < 4 or not l:
            for _ in range(rnd.choice([1, 1, 2, 30])):
                d[new] = -new; l.append(new); new += 1
        elif op < 6:
            for _ in range(min(len(l), rnd.choice([1, 2, 9]))):
                assert d.popitem() == (l[-1], -l.pop())
        elif op < 8:
            for _ in range(min(len(l), rnd.choice([1, 2, 9]))):
                k = l.pop(0)
                if od: assert d.popitem(last=False) == (k, -k)
                else: assert next(iter(d)) == k; del d[k]
        elif op == 8:
            k = l.pop(rnd.randrange(len(l))); assert d.pop(k) == -k
        elif op == 9 and od:
            for _ in range(rnd.choice([1, 3, 20])):
                k = l.pop(rnd.randrange(len(l))); l.insert(0, k); d.move_to_end(k, last=False)
        elif op == 10 and od:
            k = l.pop(rnd.randrange(len(l))); l.append(k); d.move_to_end(k)
        elif op == 11:
            k = rnd.choice(l); d[k] = d[k]; assert k in d and new not in d and -1 not in d
        if step % 7 == 0:
            assert list(d) == l and list(reversed(d)) == l[::-1] and len(d) == len(l) and list(d.values()) == [-k for k in l]
            assert all(d[k] == -k for k in l) and dict(d) == {k: -k for k in l} and list(d.copy().items()) == [(k, -k) for k in l]
    return new, len(l)
for kind in dict, collections.OrderedDict, collections.defaultdict:
    print(kind.__name__, [check(kind, 1500) for _ in range(4)])
for m in 1, 2, 3, 10, 50:
    @functools.lru_cache(maxsize=m)
    def f(x): calls.append(x); return x
    calls = []; model = []; missed = []
    for _ in range(3000):
        x = rnd.randrange(m + 5)
        assert f(x) == x
        if x in model: model.remove(x)
        else:
            missed.append(x)
            if len(model) == m: model.pop(0)
        model.append(x)
    assert calls == missed
    print(m, f.cache_info())
b = bytearray(b"abcdefghij" * 20)
v = b[:]
out = []
while b: out.append(b.pop())
print(bytes(out[::-1]) == v, b, len(v))
try: b.pop()
except IndexError as e: print(e)
b = bytearray(b"abc"); m = memoryview(b)
try: b.pop()
except BufferError as e: print(e)
