"""Base16, Base32, Base64 encodings."""
import binascii


def _b(s):
    if isinstance(s, str):
        try:
            return s.encode("ascii")
        except UnicodeEncodeError:
            raise ValueError("string argument should contain only ASCII characters") from None
    return bytes(s)


def _check(s):
    if isinstance(s, str):
        raise TypeError("a bytes-like object is required, not 'str'")
    return bytes(s)


def b64encode(s, altchars=None):
    r = binascii.b2a_base64(_check(s), newline=False)
    return r.translate(bytes.maketrans(b"+/", altchars)) if altchars is not None else r


def b64decode(s, altchars=None, validate=False):
    s = _b(s)
    if altchars is not None:
        s = s.translate(bytes.maketrans(_b(altchars), b"+/"))
    if validate:
        import re
        if not re.fullmatch(rb"[A-Za-z0-9+/]*={0,2}", s):
            raise binascii.Error("Non-base64 digit found")
    return binascii.a2b_base64(s)


standard_b64encode = b64encode
standard_b64decode = b64decode


def urlsafe_b64encode(s):
    return b64encode(s, b"-_")


def urlsafe_b64decode(s):
    return b64decode(s, b"-_")


def b16encode(s):
    return _check(s).hex().upper().encode()


def b16decode(s, casefold=False):
    s = _b(s)
    if casefold:
        s = s.upper()
    if any(c not in b"0123456789ABCDEF" for c in s):
        raise binascii.Error("Non-base16 digit found")
    return binascii.unhexlify(s)


_A32 = b"ABCDEFGHIJKLMNOPQRSTUVWXYZ234567"


def b32encode(s):
    s = _check(s)
    out = bytearray()
    for i in range(0, len(s), 5):
        c = s[i:i + 5]
        v = int.from_bytes(c.ljust(5, b"\0"), "big")
        n = {1: 2, 2: 4, 3: 5, 4: 7, 5: 8}[len(c)]
        out += bytes(_A32[v >> 35 - 5 * k & 31] for k in range(n)) + b"=" * (8 - n)
    return bytes(out)


def b32decode(s, casefold=False, map01=None):
    s = _b(s)
    if len(s) % 8:
        raise binascii.Error("Incorrect padding")
    if casefold:
        s = s.upper()
    t = s.rstrip(b"=")
    v = 0
    for c in t:
        i = _A32.find(c)
        if i < 0:
            raise binascii.Error("Non-base32 digit found")
        v = v << 5 | i
    n = len(t) * 5
    return (v >> n % 8).to_bytes(n // 8, "big")


def encodebytes(s):
    s = _check(s)
    return b"".join(binascii.b2a_base64(s[i:i + 57]) for i in range(0, len(s), 57))


decodebytes = b64decode


def b85encode(b, pad=False):
    t = b"0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz!#$%&()*+-;<=>?@^_`{|}~"
    p = -len(b) % 4
    b = bytes(b) + b"\0" * p
    out = bytearray()
    for i in range(0, len(b), 4):
        v = int.from_bytes(b[i:i + 4], "big")
        out += bytes(t[v // 85 ** k % 85] for k in (4, 3, 2, 1, 0))
    return bytes(out[:-p] if p and not pad else out)


def b85decode(b):
    t = b"0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz!#$%&()*+-;<=>?@^_`{|}~"
    b = _b(b)
    p = -len(b) % 5
    b += b"~" * p
    out = bytearray()
    for i in range(0, len(b), 5):
        v = 0
        for c in b[i:i + 5]:
            v = v * 85 + t.index(c)
        out += v.to_bytes(4, "big")
    return bytes(out[:-p] if p else out)


def a85encode(b, *, foldspaces=False, wrapcol=0, pad=False, adobe=False):
    p = -len(b) % 4
    b = bytes(b) + b"\0" * p
    out = []
    for i in range(0, len(b), 4):
        v = int.from_bytes(b[i:i + 4], "big")
        if v == 0 and (i + 4 < len(b) or not p or pad):
            out.append(b"z")
        elif foldspaces and v == 0x20202020:
            out.append(b"y")
        else:
            out.append(bytes(33 + v // 85 ** k % 85 for k in (4, 3, 2, 1, 0)))
    if out and p and not pad:
        out[-1] = out[-1][:-p]
    r = (b"<~" if adobe else b"") + b"".join(out)
    if wrapcol:
        wrapcol = max(2 if adobe else 1, wrapcol)
        xs = [r[i:i + wrapcol] for i in range(0, len(r), wrapcol)]
        if adobe and xs and len(xs[-1]) + 2 > wrapcol:
            xs.append(b"")
        r = b"\n".join(xs)
    return r + b"~>" if adobe else r


def a85decode(b, *, foldspaces=False, adobe=False, ignorechars=b" \t\n\r\v"):
    b = _b(b)
    if adobe:
        if not b.endswith(b"~>"):
            raise ValueError("Ascii85 encoded byte sequences must end with b'~>'")
        b = b[2:-2] if b.startswith(b"<~") else b[:-2]
    out, cur = bytearray(), []

    def put(p=0):
        v = 0
        for c in cur:
            v = v * 85 + c
        if v >> 32:
            raise ValueError("Ascii85 overflow")
        out.extend(v.to_bytes(4, "big")[:4 - p])
        cur.clear()
    for c in b:
        if 33 <= c <= 117:
            cur.append(c - 33)
            if len(cur) == 5:
                put()
        elif c == 122 or foldspaces and c == 121:
            if cur:
                raise ValueError(f"{chr(c)} inside Ascii85 5-tuple")
            out += b"\0\0\0\0" if c == 122 else b"    "
        elif c not in ignorechars:
            raise ValueError("Non-Ascii85 digit found: %c" % c)
    if cur:
        p = 5 - len(cur)
        cur += [84] * p
        put(p)
    return bytes(out)
