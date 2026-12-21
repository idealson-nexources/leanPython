"""Packed binary data."""
import _struct


class error(Exception):
    pass


_SIZE = {"x": 1, "c": 1, "b": 1, "B": 1, "?": 1, "h": 2, "H": 2, "i": 4, "I": 4, "l": 4, "L": 4, "q": 8, "Q": 8, "e": 2, "f": 4, "d": 8, "s": 1, "p": 1}
_NAT = {**_SIZE, "l": 8, "L": 8, "n": 8, "N": 8, "P": 8}
_cache = {}


def _parse(fmt):
    if isinstance(fmt, bytes):
        fmt = fmt.decode()
    r = _cache.get(fmt)
    if r is not None:
        return r
    order, native, body = "little", True, fmt
    if fmt[:1] in ("@", "=", "<", ">", "!"):
        native = fmt[0] == "@"
        if fmt[0] in ">!":
            order = "big"
        body = fmt[1:]
    sizes = _NAT if native else _SIZE
    items = []
    off = 0
    num = ""
    for c in body:
        if c.isspace():
            continue
        if c.isdigit():
            num += c
            continue
        if c not in sizes:
            raise error("bad char in struct format")
        n = int(num) if num else 1
        size = sizes[c]
        if native and c not in "sxpc":
            off += -off % size
        if c in "sp":
            items.append((off, c, n))
            off += n
        else:
            for _ in range(n):
                if c != "x":
                    items.append((off, c, size))
                off += size
        num = ""
    if num:
        raise error("repeat count given without format specifier")
    r = _cache[fmt] = (order, items, off)
    return r


def calcsize(fmt):
    return _parse(fmt)[2]


def pack(fmt, *args):
    order, items, total = _parse(fmt)
    if len(args) != len(items):
        raise error(f"pack expected {len(items)} items for packing (got {len(args)})")
    out = bytearray(total)
    for (off, c, n), v in zip(items, args):
        if c == "s" or c == "p":
            if not isinstance(v, (bytes, bytearray)):
                raise error(f"argument for '{c}' must be a bytes object")
            if c == "p":
                v = bytes([min(len(v), n - 1, 255)]) + v[:n - 1]
            b = bytes(v[:n]).ljust(n, b"\0")
        elif c == "c":
            if not isinstance(v, (bytes, bytearray)) or len(v) != 1:
                raise error("char format requires a bytes object of length 1")
            b = bytes(v)
        elif c == "?":
            b = b"\1" if v else b"\0"
        elif c in "efd":
            if not isinstance(v, (int, float)) and not hasattr(v, "__float__"):
                raise error("required argument is not a float")
            b = _struct.float_bits(float(v), n).to_bytes(n, order)
        else:
            if not isinstance(v, int):
                if not hasattr(v, "__index__"):
                    raise error("required argument is not an integer")
                v = v.__index__()
            v = int(v)  # subclasses may restrict comparisons
            signed = c.islower()
            lo, hi = (-(1 << 8 * n - 1), (1 << 8 * n - 1) - 1) if signed else (0, (1 << 8 * n) - 1)
            if not lo <= v <= hi:
                if c in "qQ":
                    raise error("int too large to convert" if signed or v > 0 else "argument out of range")
                raise error(f"'{c}' format requires {lo} <= number <= {hi}")
            b = v.to_bytes(n, order, signed=signed)
        out[off:off + n] = b
    return bytes(out)


def _unpack(fmt, buf):
    order, items, total = _parse(fmt)
    out = []
    for off, c, n in items:
        b = buf[off:off + n]
        if c == "s" or c == "c":
            out.append(b)
        elif c == "p":
            out.append(b[1:1 + b[0]])
        elif c == "?":
            out.append(b[0] != 0)
        elif c in "efd":
            out.append(_struct.bits_float(int.from_bytes(b, order), n))
        else:
            out.append(int.from_bytes(b, order, signed=c.islower()))
    return tuple(out)


def unpack(fmt, buffer):
    buffer = bytes(buffer)
    n = calcsize(fmt)
    if len(buffer) != n:
        raise error(f"unpack requires a buffer of {n} bytes")
    return _unpack(fmt, buffer)


def unpack_from(fmt, buffer, offset=0):
    n = calcsize(fmt)
    if offset < 0:
        offset += len(buffer)
    if len(buffer) - offset < n:
        raise error(f"unpack_from requires a buffer of at least {offset + n} bytes for unpacking {n} bytes at offset {offset} (actual buffer size is {len(buffer)})")
    return _unpack(fmt, bytes(buffer[offset:offset + n]))


def pack_into(fmt, buffer, offset, *args):
    b = pack(fmt, *args)
    if offset < 0:
        offset += len(buffer)
    if len(buffer) - offset < len(b):
        raise error(f"pack_into requires a buffer of at least {offset + len(b)} bytes for packing {len(b)} bytes at offset {offset} (actual buffer size is {len(buffer)})")
    buffer[offset:offset + len(b)] = b


def iter_unpack(fmt, buffer):
    n = calcsize(fmt)
    if n == 0:
        raise error("cannot iteratively unpack with a struct of length 0")
    if len(buffer) % n:
        raise error(f"iterative unpacking requires a buffer of a multiple of {n} bytes")
    for i in range(0, len(buffer), n):
        yield unpack(fmt, buffer[i:i + n])


class Struct:
    def __init__(self, format):
        self.format = format
        self.size = calcsize(format)

    def pack(self, *a):
        return pack(self.format, *a)

    def unpack(self, b):
        return unpack(self.format, b)

    def unpack_from(self, b, offset=0):
        return unpack_from(self.format, b, offset)

    def pack_into(self, b, o, *a):
        pack_into(self.format, b, o, *a)

    def iter_unpack(self, b):
        return iter_unpack(self.format, b)
