# What CPython's own tests hardly do: the same operations on large data. None is a program of tests/speed/programs.py.
import array, bisect, gc, os, random, string, weakref
r = random.Random(7)
words = ["".join(r.choices(string.ascii_letters + "_", k=r.randint(1, 12))) for _ in range(6000)]
text = " ".join(words); lines = "\n".join(words); wide = "é" + text; far = "€" + text[:20000]; much = "😀" + text[:20000]
for _ in range(15):
    for t in (text, wide, far, much):
        t.swapcase(); t.casefold(); t.title(); t.capitalize(); t.lower().islower(); t.upper().isupper(); t.isascii(); t.isalpha(); t.isidentifier()
        t.replace("a", "bc"); t.replace("The", ""); t.replace("e", "i"); t.count("ab"); t.find("zzzz"); t.rfind("qqq"); t.partition("zzz")
        t.split(" "); t.splitlines(); t.strip("ab"); t.expandtabs(); t.zfill(len(t) + 3); t.translate({97: "x", 98: None}); t[::-1]; t[5:-5] == t[5:-5]
        t.encode("utf-8").decode("utf-8"); t.encode("utf-16"); hash(t[1:]); "x" in t; t.center(len(t) + 9); t * 2; t.encode("ascii", "replace")
    b = text.encode(); m = bytearray(b)
    b.upper(); b.lower(); b.swapcase(); b.title(); b.replace(b"a", b"zz"); b.count(b"th"); b.split(); b.find(b"\0"); b.hex(); bytes.fromhex(b.hex()); b[::-1]
    b.translate(bytes(range(255, -1, -1)), b"aeiou"); m.translate(bytes.maketrans(b"abc", b"xyz")); m.reverse(); bytes(list(b[:5000])); bytearray(iter(b[:5000])); b.isalnum(); b.strip(b"xyz")
    m[10:200] = b"q" * 50; m.extend(range(200)); del m[::3]; memoryview(b)[::2].tobytes(); array.array("H", range(3000)).byteswap(); array.array("d", range(3000)).tolist()
class K:
    def __init__(s, v): s.v = v
    def __lt__(s, o): return s.v < o.v
ints = [r.randrange(10**6) for _ in range(12000)]; bigs = [r.randrange(10**30) for _ in range(3000)]; flo = [r.gauss(0, 1) for _ in range(12000)]
for _ in range(12):
    for x in (ints, bigs, flo, words, [w.encode() for w in words], [(a % 50, b) for a, b in zip(ints, words)], [[a % 9, b] for a, b in zip(ints, flo)], ints[:5000] + flo[:5000], sorted(ints), sorted(ints)[::-1]):
        y = list(x); y.sort(); y.sort(reverse=True); min(x); max(x); y.reverse(); y.index(x[-1])
    sorted(words, key=str.lower); sorted(ints, key=lambda a: -a); sorted(map(K, ints[:2000])); min(words, key=len)
    q = []; [bisect.insort(q, a) for a in ints[:2000]]; set(ints) & set(ints[::2]); dict(zip(words, ints)); dict.fromkeys(ints); frozenset(words) - set(words[:100]); sum(flo); sum(ints); ints.count(5)
class N:
    __slots__ = "a", "b", "__weakref__"
class P: pass
for i in range(12):
    keep = [N() for _ in range(15000)]; tree = {w: (w, [i], {i: w}) for w in words}; ring = [P() for _ in range(8000)]
    for a, b in zip(ring, ring[1:] + ring[:1]): a.next = b; a.data = [b, (a,)]
    for a, b in zip(keep, keep[1:]): a.a = b; a.b = None
    w = [weakref.ref(a) for a in ring[::9]]; gc.collect(); del ring, a, b; gc.collect(); gc.collect(0); assert not any(x() for x in w); del keep, tree, w
