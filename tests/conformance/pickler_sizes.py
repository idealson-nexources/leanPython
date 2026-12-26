# `sys.getsizeof` of picklers and unpicklers: the memo, the marks, the buffer and the last line, as CPython's grow.
import _pickle, io, pickle, sys
size = sys.getsizeof
p = _pickle.Pickler(io.BytesIO())
print(size(p), object.__sizeof__(p))
seen = [size(p)]
for i in range(3000):
    p.dump(str(i))
    if size(p) != seen[-1]: seen.append(size(p)); print(i, seen[-1])
p.clear_memo()
print("cleared", size(p), len(p.memo.copy()))
q = _pickle.Pickler(io.BytesIO())
q.memo = p.memo
print("copied", size(q))
q.memo = {}
print("empty", size(q))
q.memo = {i: (i, str(i)) for i in range(100)}
print("dict", size(q))
q.dump([str(i) + "x" for i in range(60000)])
print("large", size(q))
q.__init__(io.BytesIO())
print("again", size(q))
class Bad:
    def __reduce__(self): raise ValueError
try: q.dump(Bad())
except ValueError: print("failed", size(q))
q.dump(1); print("then", size(q))
class Asks(_pickle.Pickler):
    __slots__ = ("a", "b")
    def reducer_override(self, o):
        print("during", size(self)); return NotImplemented
a = Asks(io.BytesIO()); print(size(a)); a.dump(Bad.__reduce__); print(size(a))

def nested(n):
    x = 0
    for _ in range(n): x = [x, x]
    return x
def load(data, **kw):
    u = _pickle.Unpickler(io.BytesIO(data), **kw)
    before = size(u)
    for _ in range(kw.pop("times", 1)): u.load()
    return before, size(u), object.__sizeof__(u)
for protocol in range(6):
    print(protocol, *(load(pickle.dumps(o, protocol))[:2] for o in (0, "text", [0] * 100, [str(i) for i in range(32)], [str(i) for i in range(33)], [str(i) for i in range(70)], [str(i) for i in range(2000)], nested(19), nested(20), nested(21), nested(100), {i: {str(i): (i,)} for i in range(70)}, 2.5, 10 ** 40, None)))
print(load(pickle.dumps(1), encoding="UTF-16", errors="replace"))
print(load(b"I1\np500\n0I2\np20\n."), load(b"I1\nq\x200I2\nr\x00\x01\x00\x00."), load(b"(((((((((((((((((((((I12345\n."))
u = _pickle.Unpickler(io.BytesIO(pickle.dumps(["ab", "cd"] + [str(i) for i in range(90)])))
u.load(); print(size(u)); u.memo.clear(); print(size(u))
v = _pickle.Unpickler(io.BytesIO(pickle.dumps([])))
v.memo = u.memo; print(size(v)); v.memo = dict.fromkeys(range(10)); print(size(v)); v.__init__(io.BytesIO()); print(size(v))
