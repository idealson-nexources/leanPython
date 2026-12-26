# The compressed bytes are those of zlib, whatever the level, the strategy, the window, the memory and the pieces.
import zlib, random, hashlib
r = random.Random(7)
words = [bytes(r.choices(b"abcdefghijklmnopqrstuvwxyz", k=r.randint(1, 9))) for _ in range(400)]
text = b" ".join(r.choices(words, k=16000))
skew = bytes(min(255, int(r.expovariate(0.05))) for _ in range(40000))
data = {"empty": b"", "a": b"a", "ab3": b"ababab", "text": text, "rand": r.randbytes(70000), "zeros": bytes(90000), "skew": skew,
        "fib": b"".join(bytes([i]) * f for i, f in enumerate([1,1,2,3,5,8,13,21,34,55,89,144,233,377,610,987,1597,2584,4181,6765])),
        "mix": text[:40000] + r.randbytes(30000) + bytes(9000) + text, "far": r.randbytes(32000) * 3, "short": text[:700]}
h = lambda b: f"{len(b)}:{hashlib.md5(b).hexdigest()[:10]}"
for n, d in data.items():
    for lv in range(-1, 10):
        print(n, lv, h(zlib.compress(d, lv)), h(zlib.compress(d, lv, -15)), h(zlib.compress(d, lv, 31)))
    for wb in (9, 12, -10, 25) if n in ("text", "mix", "ab3") else ():
        for mem in (1, 9):
            for st in range(5):
                for lv in (0, 1, 6):
                    c = zlib.compressobj(lv, 8, wb, mem, st); b = c.compress(d[:30000]) + c.flush()
                    print(n, wb, mem, st, lv, h(b), zlib.decompress(b, wb) == d[:30000])
for lv in (0, 1, 4, 6, 9):
    for st in range(5):
        for z in (b"", b"ab", text[:500], text):
            c = zlib.compressobj(lv, 8, 12, 8, st, z) if z else zlib.compressobj(lv, strategy=st)
            out = []; i = 0; q = random.Random(lv * 7 + st)
            while i < 90000:
                k = q.choice((0, 1, 2, 3, 100, 261, 262, 5000, 40000))
                out.append(c.compress(data["mix"][i:i + k])); i += k
                m = q.choice((0, 0, 0, 1, 2, 3, 5)); out.append(c.flush(m))
                if q.random() < .1: out.append(c.copy().flush())
            out.append(c.flush())
            print(lv, st, len(z), h(b"|".join(out)))
