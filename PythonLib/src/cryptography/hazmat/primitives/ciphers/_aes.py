"""AES block encryption (forward direction only: CTR and GCM need nothing else)."""


def _tables():
    exp, log = [0] * 512, [0] * 256
    x = 1
    for i in range(255):
        exp[i] = exp[i + 255] = x
        log[x] = i
        x ^= x << 1 ^ (0x11B if x & 0x80 else 0)
        x &= 0xFF
    sb = []
    for i in range(256):
        v = exp[255 - log[i]] if i else 0
        r = v
        for _ in range(4):
            v = (v << 1 | v >> 7) & 0xFF
            r ^= v
        sb.append(r ^ 0x63)
    m2 = [(i << 1 ^ (0x11B if i & 0x80 else 0)) for i in range(256)]
    t0 = [m2[s] << 24 | s << 16 | s << 8 | m2[s] ^ s for s in sb]
    ror = lambda w, n: w >> n | (w << 32 - n) & 0xFFFFFFFF
    return sb, m2, t0, [ror(w, 8) for w in t0], [ror(w, 16) for w in t0], [ror(w, 24) for w in t0]


_SB, _M2, _T0, _T1, _T2, _T3 = _tables()


def expand(key):
    n = len(key) // 4
    w = [int.from_bytes(key[4 * i:4 * i + 4], "big") for i in range(n)]
    sub = lambda t: _SB[t >> 24] << 24 | _SB[t >> 16 & 255] << 16 | _SB[t >> 8 & 255] << 8 | _SB[t & 255]
    rc = 1
    for i in range(n, 4 * (n + 7)):
        t = w[i - 1]
        if i % n == 0:
            t = sub((t << 8 | t >> 24) & 0xFFFFFFFF) ^ rc << 24
            rc = _M2[rc]
        elif n > 6 and i % n == 4:
            t = sub(t)
        w.append(w[i - n] ^ t)
    return w


def block(w, v):
    """Encrypt the 128-bit integer `v`."""
    a, b, c, d = (v >> 96) ^ w[0], (v >> 64 & 0xFFFFFFFF) ^ w[1], (v >> 32 & 0xFFFFFFFF) ^ w[2], (v & 0xFFFFFFFF) ^ w[3]
    T0, T1, T2, T3, S = _T0, _T1, _T2, _T3, _SB
    for i in range(4, len(w) - 4, 4):
        a, b, c, d = (T0[a >> 24] ^ T1[b >> 16 & 255] ^ T2[c >> 8 & 255] ^ T3[d & 255] ^ w[i],
                      T0[b >> 24] ^ T1[c >> 16 & 255] ^ T2[d >> 8 & 255] ^ T3[a & 255] ^ w[i + 1],
                      T0[c >> 24] ^ T1[d >> 16 & 255] ^ T2[a >> 8 & 255] ^ T3[b & 255] ^ w[i + 2],
                      T0[d >> 24] ^ T1[a >> 16 & 255] ^ T2[b >> 8 & 255] ^ T3[c & 255] ^ w[i + 3])
    r = 0
    k = len(w) - 4
    for p, q, s, t in ((a, b, c, d), (b, c, d, a), (c, d, a, b), (d, a, b, c)):
        r = r << 32 | (S[p >> 24] << 24 | S[q >> 16 & 255] << 16 | S[s >> 8 & 255] << 8 | S[t & 255]) ^ w[k]
        k += 1
    return r


def ctr(w, start, data, bits=128):
    """Counter mode; only the low `bits` of the counter are incremented."""
    out = []
    hi, lo, m = start >> bits << bits, start & (1 << bits) - 1, (1 << bits) - 1
    for i in range(0, len(data), 16):
        b = data[i:i + 16]
        k = block(w, hi | lo)
        out.append((int.from_bytes(b, "big") ^ k >> 8 * (16 - len(b))).to_bytes(len(b), "big"))
        lo = lo + 1 & m
    return b"".join(out)
