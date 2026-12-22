import enum
import hashlib
import os
import time

RESERVED_NCS, RFC_4122, RESERVED_MICROSOFT, RESERVED_FUTURE = (
    "reserved for NCS compatibility", "specified in RFC 4122", "reserved for Microsoft compatibility", "reserved for future definition")


class SafeUUID(enum.Enum):
    safe = 0
    unsafe = -1
    unknown = None


class UUID:
    __slots__ = ("int", "is_safe")

    def __init__(self, hex=None, bytes=None, bytes_le=None, fields=None, int=None, version=None, *, is_safe=SafeUUID.unknown):
        if [hex, bytes, bytes_le, fields, int].count(None) != 4:
            raise TypeError("one of the hex, bytes, bytes_le, fields, or int arguments must be given")
        if hex is not None:
            hex = hex.replace("urn:", "").replace("uuid:", "").strip("{}").replace("-", "")
            if len(hex) != 32:
                raise ValueError("badly formed hexadecimal UUID string")
            int = _int(hex, 16)
        elif bytes_le is not None:
            if len(bytes_le) != 16:
                raise ValueError("bytes_le is not a 16-char string")
            bytes = bytes_le[3::-1] + bytes_le[5:3:-1] + bytes_le[7:5:-1] + bytes_le[8:]
        elif fields is not None:
            if len(fields) != 6:
                raise ValueError("fields is not a 6-tuple")
            int = 0
            for i, (v, b) in enumerate(zip(fields, (32, 16, 16, 8, 8, 48))):
                if not 0 <= v < 1 << b:
                    raise ValueError(f"field {i + 1} out of range (need a {b}-bit value)")
                int = int << b | v
        if bytes is not None:
            if len(bytes) != 16:
                raise ValueError("bytes is not a 16-char string")
            int = _int.from_bytes(bytes, "big")
        if not 0 <= int < 1 << 128:
            raise ValueError("int is out of range (need a 128-bit value)")
        if version is not None:
            if not 1 <= version <= 5:
                raise ValueError("illegal version number")
            int = int & ~(0xc000 << 48) | 0x8000 << 48
            int = int & ~(0xf000 << 64) | version << 76
        object.__setattr__(self, "int", int)
        object.__setattr__(self, "is_safe", is_safe)

    def __setattr__(self, n, v):
        raise TypeError("UUID objects are immutable")

    def __eq__(self, o):
        return self.int == o.int if isinstance(o, UUID) else NotImplemented

    def __lt__(self, o):
        return self.int < o.int if isinstance(o, UUID) else NotImplemented

    def __gt__(self, o):
        return self.int > o.int if isinstance(o, UUID) else NotImplemented

    def __le__(self, o):
        return self.int <= o.int if isinstance(o, UUID) else NotImplemented

    def __ge__(self, o):
        return self.int >= o.int if isinstance(o, UUID) else NotImplemented

    def __hash__(self):
        return hash(self.int)

    def __int__(self):
        return self.int

    def __repr__(self):
        return f"{type(self).__name__}({str(self)!r})"

    def __str__(self):
        h = self.hex
        return f"{h[:8]}-{h[8:12]}-{h[12:16]}-{h[16:20]}-{h[20:]}"

    hex = property(lambda s: "%032x" % s.int)
    bytes = property(lambda s: s.int.to_bytes(16, "big"))
    urn = property(lambda s: "urn:uuid:" + str(s))
    time_low = property(lambda s: s.int >> 96)
    time_mid = property(lambda s: s.int >> 80 & 0xffff)
    time_hi_version = property(lambda s: s.int >> 64 & 0xffff)
    clock_seq_hi_variant = property(lambda s: s.int >> 56 & 0xff)
    clock_seq_low = property(lambda s: s.int >> 48 & 0xff)
    node = property(lambda s: s.int & 0xffffffffffff)
    clock_seq = property(lambda s: (s.clock_seq_hi_variant & 0x3f) << 8 | s.clock_seq_low)
    time = property(lambda s: (s.time_hi_version & 0xfff) << 48 | s.time_mid << 32 | s.time_low)
    fields = property(lambda s: (s.time_low, s.time_mid, s.time_hi_version, s.clock_seq_hi_variant, s.clock_seq_low, s.node))

    @property
    def bytes_le(self):
        b = self.bytes
        return b[3::-1] + b[5:3:-1] + b[7:5:-1] + b[8:]

    @property
    def variant(self):
        if not self.int & 0x8000 << 48:
            return RESERVED_NCS
        if not self.int & 0x4000 << 48:
            return RFC_4122
        return RESERVED_FUTURE if self.int & 0x2000 << 48 else RESERVED_MICROSOFT

    @property
    def version(self):
        return self.int >> 76 & 0xf if self.variant == RFC_4122 else None


_int = int
_node = None


def getnode():
    global _node
    if _node is None:
        _node = _int.from_bytes(os.urandom(6), "big") | 1 << 40
    return _node


def uuid1(node=None, clock_seq=None):
    t = time.time_ns() // 100 + 0x01b21dd213814000
    c = _int.from_bytes(os.urandom(2), "big") & 0x3fff if clock_seq is None else clock_seq
    return UUID(fields=(t & 0xffffffff, t >> 32 & 0xffff, t >> 48 & 0xfff, c >> 8 & 0x3f, c & 0xff, getnode() if node is None else node), version=1)


def _named(h, v):
    def f(namespace, name):
        return UUID(bytes=h(namespace.bytes + (name.encode() if isinstance(name, str) else name)).digest()[:16], version=v)
    return f


uuid3, uuid5 = _named(hashlib.md5, 3), _named(hashlib.sha1, 5)


def uuid4():
    return UUID(bytes=os.urandom(16), version=4)


NAMESPACE_DNS = UUID("6ba7b810-9dad-11d1-80b4-00c04fd430c8")
NAMESPACE_URL = UUID("6ba7b811-9dad-11d1-80b4-00c04fd430c8")
NAMESPACE_OID = UUID("6ba7b812-9dad-11d1-80b4-00c04fd430c8")
NAMESPACE_X500 = UUID("6ba7b814-9dad-11d1-80b4-00c04fd430c8")
