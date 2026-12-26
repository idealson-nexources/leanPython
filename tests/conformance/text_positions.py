# Positions in long texts of characters of every width: what is found by position is compared with the same on a list of characters.
import io, json, re, random, sys, threading, zlib, binascii

R = random.Random(5)
KINDS = {
    'ascii': 'abc \n"', 'two': '\u00e9\u00e0\u07ff', 'three': '\u20ac\u4e2d\uffff', 'four': '\U0001f600\U0010ffff\U00010000',
    'mixed': 'ab\u00e9\u20ac\U0001f600 \n', 'rare': 'a' * 99 + '\u00e9', 'surrogates': 'a\ud800\udfff\u00e9',
}
def text(kind, n): return ''.join(R.choice(KINDS[kind]) for _ in range(n))
def places(n):
    near = [0, 1, 7, 8, 31, 32, 33, 63, 64, 127, 128, 129, 130, 255, 256, 257, n // 2 - 1, n // 2, n // 2 + 1]
    near += [n - k for k in near if k < n] + [n, n + 1, n + 40]
    return near + [-k - 1 for k in near[:12]] + [R.randrange(-n, n) for _ in range(60)]
def last(c, p, lo, hi):
    for i in range(hi - len(p), lo - 1, -1):
        if c[i:i + len(p)] == p: return i
    return -1
def first(c, p, lo, hi):
    for i in range(lo, hi - len(p) + 1):
        if c[i:i + len(p)] == p: return i
    return -1

def check(s):
    c, n, bad, sums = list(s), len(s), 0, 0
    def same(a, b):
        nonlocal bad, sums
        sums = zlib.crc32(repr(a).encode('ascii', 'backslashreplace'), sums)
        if a != b: bad += 1
    j = ''.join
    for i in places(n):
        if -n <= i < n: same(s[i], c[i])
        for k in (0, 1, 3, 40, 300, R.randrange(n)):
            same(s[i:i + k], j(c[i:i + k])); same(s[i:k], j(c[i:k]))
            for step in (2, 7, -1, -3): same(s[i:i + k:step], j(c[i:i + k:step])); same(s[i + k:i:step], j(c[i + k:i:step]))
            lo, hi, _ = slice(i, i + k).indices(n)
            inside = i <= n
            for p in (s[i:i + 2], s[i + k - 2:i + k], s[i:i + 20], 'a', '\u00e9', '', 'zz'):
                q = list(p)
                if lo > hi or not inside: continue
                same(s.find(p, i, i + k) if i + k >= 0 or i >= 0 else 0, first(c, q, *slice(i, i + k).indices(n)[:2]) if i + k >= 0 or i >= 0 else 0)
                same(s.rfind(p, lo, hi), last(c, q, lo, hi))
                same(s.startswith(p, lo, hi), c[lo:hi][:len(q)] == q)
                same(s.endswith((p, 'zzz'), lo, hi), len(q) <= hi - lo and c[hi - len(q):hi] == q)
                same(s.count(p, lo, hi), j(c[lo:hi]).count(p))
    return bad, sums

for kind in KINDS:
    for n in (100, 300, 700):
        print(kind, n, *check(text(kind, n)))

print('-- past the end')
s = text('mixed', 400)
for f in (s.find, s.rfind, s.count, s.startswith, s.endswith): print(f('', 400), f('', 401), f('', 300, 200), f('', -9999, 9999))
for f in (s.index, s.rindex):
    try: f('zz', 200)
    except ValueError as e: print(e)
for i in (400, -401, 10 ** 30):
    try: s[i]
    except IndexError as e: print(e)

print('-- several texts by turns, and texts that grow and go away')
texts = [text(k, 500) for k in KINDS]
lists = [list(t) for t in texts]
print(sum(t[i] != c[i] or t[i:i + 5] != ''.join(c[i:i + 5]) for i in range(500) for t, c in zip(texts, lists)))
s, c, bad = '', [], 0
for i in range(1500):
    x = R.choice(KINDS['mixed']); s += x; c.append(x)
    bad += s[-1] != x or s[i // 2] != c[i // 2] or s[i // 3:i // 3 + 4] != ''.join(c[i // 3:i // 3 + 4])
print(bad)
bad = 0
for i in range(3000):      # the same address again, with another text of the same size
    a, b = ('\u00e9a' if i % 2 else 'a\u00e9'), i % 200 + 150
    s = a * 200
    bad += s[b] != a[b % 2] or s[b:b + 3] != (a * 3)[b % 2:][:3] or s[b] != a[b % 2]
    del s
print(bad)

print('-- threads')
wrong = []
def walk(k):
    s = text('mixed', 900); c = list(s)
    for i in range(k, 900 * 4):
        if s[i % 900] != c[i % 900] or s[i % 900:][:2] != ''.join(c[i % 900:i % 900 + 2]): wrong.append(i)
ts = [threading.Thread(target=walk, args=(k,)) for k in range(6)]
sys.setswitchinterval(1e-5)
for t in ts: t.start()
for t in ts: t.join()
print(wrong)

print('-- re')
for kind in ('mixed', 'rare', 'three', 'surrogates'):
    s, o = text(kind, 600), text('mixed', 600)
    c, d = list(s), list(o)
    one, two, bad = re.compile('.', re.S), re.compile('[^a]?', re.S), 0
    for i in range(600):
        bad += one.match(s, i).group() != c[i] or one.fullmatch(o, i, i + 1).group() != d[i] or two.match(s, i).group() != (c[i] if c[i] != 'a' else '')
        bad += re.sub('b', '', 'abc') != 'ac' or two.search(s, i, i + 2).span() != ((i, i + 1) if c[i] != 'a' else (i, i))
    print(kind, bad)

print('-- json')
v = [{'\u00e9' * (i % 5): i, 'k': '\U0001f600'} for i in range(60)]
s = ' \u00e9 '.join(json.dumps(x, ensure_ascii=False) for x in v)
i, out, dec = 0, [], json.JSONDecoder()
while True:
    x, i = dec.raw_decode(s, i); out.append(x)
    if i == len(s): break
    i += 3
print(out == v, dec.raw_decode(s, s.index('{', 500)), dec.scan_once(s, s.index('{', 100)))

print('-- StringIO')
for kind in KINDS:
    s = text(kind, 300); c = list(s); f = io.StringIO(s, newline=''); p = bad = 0
    for _ in range(600):
        w = R.randrange(6)
        if w == 0: p = R.randrange(len(c) + 5); f.seek(p)
        elif w == 1: k = R.randrange(9); bad += f.read(k) != ''.join(c[p:p + k]); p = max(p, min(len(c), p + k))
        elif w == 2:
            t = text(R.choice(list(KINDS)), R.randrange(6)); f.write(t)
            if t:
                c += ['\0'] * (p - len(c)); c[p:p + len(t)] = t; p += len(t)
        elif w == 3 and R.random() < .1: k = R.randrange(len(c) // 2, len(c) + 3); f.truncate(k); del c[k:]
        elif w == 4: got = f.getvalue(); bad += got != ''.join(c)
        elif w == 5: bad += f.tell() != p
    print(kind, bad, len(f.getvalue()) == len(c), f.getvalue() == ''.join(c))
f = io.StringIO('a\u00e9' * 100); kept = f.getvalue(); f.seek(3); f.write('XYZ'); print(kept == 'a\u00e9' * 100, f.getvalue()[:8], f.read(2))

print('-- compressobj, byte by byte')
data = bytes(R.randrange(97, 105) for _ in range(140000))
c = zlib.compressobj(); out = b''.join(c.compress(data[i:i + 1]) for i in range(len(data))) + c.flush()
print(zlib.decompress(out) == data)
