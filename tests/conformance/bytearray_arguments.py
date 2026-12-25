# A method of a bytearray whose argument changes the object: `__index__` or `__buffer__` empties it, makes it longer, or puts other bytes in it.
# What CPython does with memory that it gave back is left out: `find`, `index`, `count`, `startswith`, `endswith`, `in`, `b[i] = x` and `b[i:j] = x` note
# the address of the bytes before they convert their arguments, so that only a change that keeps the size has a meaning.
class I:
    def __init__(self, n, f): self.n, self.f = n, f
    def __index__(self): self.f(); return self.n
class B:
    def __init__(self, x, f): self.x, self.f = x, f
    def __buffer__(self, flags): self.f(); return memoryview(self.x)
def t(name, op, change=None):
    b = bytearray(b"a,b,c")
    f = (lambda: change(b)) if change else b.clear
    try: r = op(b, lambda n: I(n, f), lambda x: B(x, f))
    except Exception as e: r = f"{type(e).__name__}: {e}"
    print(name, r, b)
X = lambda b: b.__setitem__(slice(None), b"x,y,z")   # same size: same memory
G = lambda b: b.extend(b",d,e")
for n, c in ("clear", None), ("same size", X), ("longer", G):
    print("--", n)
    if c is not G:
        t("setitem", lambda b, i, B: b.__setitem__(i(1), 65), c)
        t("setitem value", lambda b, i, B: b.__setitem__(1, i(65)), c)
        t("setslice", lambda b, i, B: b.__setitem__(slice(i(1), 3), b"QQQQ"), c)
    t("split", lambda b, i, B: b.split(b",", i(1)), c)
    t("rsplit", lambda b, i, B: b.rsplit(b",", i(1)), c)
    t("split None", lambda b, i, B: b.split(None, i(1)), c)
    t("replace", lambda b, i, B: b.replace(b",", b"-", i(1)), c)
    t("slice", lambda b, i, B: b[i(1):], c)
    t("item", lambda b, i, B: b[i(1)], c)
    t("pop", lambda b, i, B: b.pop(i(1)), c)
    t("insert", lambda b, i, B: b.insert(i(1), 7), c)
    t("mul", lambda b, i, B: b * i(2), c)
    t("ljust", lambda b, i, B: b.ljust(i(8), b"."), c)
    t("center", lambda b, i, B: b.center(i(8)), c)
    t("zfill", lambda b, i, B: b.zfill(i(8)), c)
    t("expandtabs", lambda b, i, B: b.expandtabs(i(8)), c)
    t("splitlines", lambda b, i, B: b.splitlines(i(1)), c)
    t("strip", lambda b, i, B: b.strip(B(b"a")), c)
    t("translate", lambda b, i, B: b.translate(None, B(b",")), c)
    t("translate table", lambda b, i, B: b.translate(B(bytes(range(256)))), c)
    t("partition", lambda b, i, B: b.partition(B(b",")), c)
    t("replace buffer", lambda b, i, B: b.replace(B(b","), b"-"), c)
    t("removeprefix", lambda b, i, B: b.removeprefix(B(b"a")), c)
    t("removesuffix", lambda b, i, B: b.removesuffix(B(b"c")), c)
    t("join", lambda b, i, B: b.join([B(b"1"), b"2"]), c)
    t("add", lambda b, i, B: b + B(b"1"), c)
    t("iadd", lambda b, i, B: b.__iadd__(B(b"1")), c)
    t("extend", lambda b, i, B: b.extend([i(65)]), c)
    t("append", lambda b, i, B: b.append(i(65)), c)
    t("delitem", lambda b, i, B: b.__delitem__(i(1)), c)
    t("remove", lambda b, i, B: b.remove(i(97)), c)
    t("hex", lambda b, i, B: b.hex(",", i(1)), c)
    t("eq", lambda b, i, B: b == B(b"a,b,c"), c)
print("-- same size, the others")
for c in X,:
    t("find", lambda b, i, B: b.find(b"y", i(0)), c)
    t("find byte", lambda b, i, B: b.find(i(ord("y"))), c)
    t("rfind", lambda b, i, B: b.rfind(b"y", i(0)), c)
    t("index", lambda b, i, B: b.index(b"y", i(0)), c)
    t("rindex", lambda b, i, B: b.rindex(b"y", i(0)), c)
    t("count", lambda b, i, B: b.count(b"y", i(0)), c)
    t("count buffer", lambda b, i, B: b.count(B(b"y")), c)
    t("startswith", lambda b, i, B: b.startswith(b"x", i(0)), c)
    t("endswith", lambda b, i, B: b.endswith(b"z", i(0)), c)
    t("startswith buffer", lambda b, i, B: b.startswith(B(b"x")), c)
    t("contains", lambda b, i, B: i(ord("y")) in b, c)
