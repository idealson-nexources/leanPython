# The compressed bytes are those of liblzma 5.4, whatever the preset, the mode, the search, the sizes and the pieces.
import lzma, random, hashlib
h = lambda b: (len(b), hashlib.md5(b).hexdigest()[:8])
r = random.Random(3)
words = [r.randbytes(r.randrange(2, 12)).hex().encode() for _ in range(300)]
text = b" ".join(r.choice(words) for _ in range(6000))
mixed = bytearray()
while len(mixed) < 110000:
    k = r.randrange(6)
    if k == 0: mixed += r.randbytes(r.randrange(1, 3000))
    elif k == 1: mixed += bytes([r.randrange(256)]) * r.randrange(1, 700)
    elif k == 2: p = r.randrange(max(1, len(mixed))); mixed += mixed[p:p + r.randrange(2, 2000)]
    elif k == 3: mixed += b"".join(r.choice(words) for _ in range(r.randrange(1, 200)))
    elif k == 4: mixed += b"".join(i.to_bytes(4, "little") for i in range(r.randrange(1000), 1500))
    else: mixed += bytes(r.choices(range(4), k=r.randrange(1, 900)))
mixed = bytes(mixed)
hard = r.randbytes(70000) + text[:50000] + r.randbytes(70001) + text[20000:60000]
data = {"empty": b"", "one": b"a", "abc": b"abcabcabc", "x": b"x" * 100000, "text": text, "mixed": mixed, "hard": hard, "short": [text[i:i + n] for n in range(1, 40) for i in (5, 77)]}
F = [{}, *({"preset": p} for p in [0, 1, 3, 4, 5, 9]), *({"preset": p | lzma.PRESET_EXTREME} for p in (3, 9))]
def show(*what, f):
    try: print(*what, f(), flush=True)
    except Exception as e: print(*what, type(e).__name__, e, flush=True)

for n, d in data.items():
    for a in F:
        for fmt in (lzma.FORMAT_XZ, lzma.FORMAT_ALONE):
            if n == "short":
                if a.get("preset", 6) in (6, 4, 0): show(n, a, fmt, f=lambda: h(b"".join(lzma.compress(x, format=fmt, **a) for x in d)))
            else: show(n, a, fmt, f=lambda: h(lzma.compress(d, format=fmt, **a)))
mfs = dict(hc3=lzma.MF_HC3, hc4=lzma.MF_HC4, bt2=lzma.MF_BT2, bt3=lzma.MF_BT3, bt4=lzma.MF_BT4)
for m in mfs:
    for mode in (lzma.MODE_FAST, lzma.MODE_NORMAL):
        for nice in (2, 5, 273):
            for more in ({}, {"depth": 3}, {"depth": 1000, "lc": 0, "lp": 2, "pb": 0}, {"dict_size": 4096, "pb": 4, "lc": 4}, {"dict_size": 100000, "lc": 1, "lp": 3}):
                f = [{"id": lzma.FILTER_LZMA2, "mode": mode, "mf": mfs[m], "nice_len": nice, **more}]
                show(m, mode, nice, more, f=lambda: [h(lzma.compress(d, format=lzma.FORMAT_RAW, filters=f)) for d in (text[:9000], mixed[:9000])])
# in pieces
for size in (7, 65536):
    c = lzma.LZMACompressor(preset=6); o = b"".join(c.compress(mixed[i:i + size]) for i in range(0, 40000, size)) + c.flush(); print(size, h(o))
