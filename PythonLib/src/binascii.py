"""Conversions between binary and ASCII."""


class Error(ValueError):
    pass


class Incomplete(Exception):
    pass


def hexlify(data, *a):
    return bytes(data).hex(*a).encode()


b2a_hex = hexlify


def unhexlify(s):
    if isinstance(s, (bytes, bytearray)):
        s = s.decode("latin-1")
    if len(s) % 2:
        raise Error("Odd-length string")
    try:
        return bytes(int(s[i:i + 2], 16) if s[i:i + 2].isalnum() else int("x") for i in range(0, len(s), 2))
    except ValueError:
        raise Error("Non-hexadecimal digit found") from None


a2b_hex = unhexlify
_T = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
_D = {c: i for i, c in enumerate(_T.encode())}


def b2a_base64(data, *, newline=True):
    data = bytes(data)
    out = []
    n = len(data)
    for i in range(0, n, 3):
        c = data[i:i + 3]
        v = int.from_bytes(c.ljust(3, b"\0"), "big")
        out.append(_T[v >> 18] + _T[v >> 12 & 63] + (_T[v >> 6 & 63] if len(c) > 1 else "=") + (_T[v & 63] if len(c) > 2 else "="))
    return ("".join(out) + ("\n" if newline else "")).encode()


def a2b_base64(s, *, strict_mode=False):
    if isinstance(s, str):
        s = s.encode("ascii")
    out = bytearray()
    acc = bits = count = pads = 0
    for c in s:
        if c == 61:
            pads += 1
            if count % 4 >= 2 and count % 4 + pads >= 4:
                return bytes(out)
            continue
        v = _D.get(c)
        if v is None:
            if strict_mode:
                raise Error("Only base64 data is allowed")
            continue
        pads = 0
        acc = acc << 6 | v
        bits += 6
        count += 1
        if bits >= 8:
            bits -= 8
            out.append(acc >> bits & 255)
            acc &= (1 << bits) - 1
    if count % 4 == 1:
        raise Error(f"Invalid base64-encoded string: number of data characters ({count}) cannot be 1 more than a multiple of 4")
    if count % 4:
        raise Error("Incorrect padding")
    return bytes(out)


def crc32(data, crc=0):
    crc ^= 0xFFFFFFFF
    for b in data:
        crc = _CRC[(crc ^ b) & 255] ^ (crc >> 8)
    return crc ^ 0xFFFFFFFF


def _mk():
    out = []
    for n in range(256):
        for _ in range(8):
            n = 0xEDB88320 ^ (n >> 1) if n & 1 else n >> 1
        out.append(n)
    return out


_CRC = _mk()
