"""Secure hashes."""
from _tools import blake2 as _blake2, digest as _digest, romix as _romix

_ALG = {"md5": (16, 64), "sha1": (20, 64), "sha224": (28, 64), "sha256": (32, 64), "sha384": (48, 128), "sha512": (64, 128),
        "sha3_224": (28, 144), "sha3_256": (32, 136), "sha3_384": (48, 104), "sha3_512": (64, 72), "shake_128": (0, 168), "shake_256": (0, 136)}
algorithms_guaranteed = algorithms_available = set(_ALG) | {"blake2b", "blake2s"}


class _Hash:
    def __init__(self, name, data=b""):
        self.name = name
        self.digest_size, self.block_size = _ALG[name]
        self._b = bytearray()
        self.update(data)

    def update(self, data):
        if isinstance(data, str):
            raise TypeError("Strings must be encoded before hashing")
        self._b += data

    def copy(self):
        return type(self)(self.name, self._b)

    def digest(self):
        return _digest(self.name, 0, bytes(self._b))

    def hexdigest(self):
        return self.digest().hex()

    def __repr__(self):
        return f"<{self.name} _hashlib.HASH object @ {id(self):#x}>"


class _Shake(_Hash):
    def digest(self, length):
        return _digest(self.name, length, bytes(self._b))

    def hexdigest(self, length):
        return self.digest(length).hex()


class _Blake2:
    def __init__(self, data=b"", /, *, digest_size=None, key=b"", salt=b"", person=b"", fanout=1, depth=1, leaf_size=0, node_offset=0,
                 node_depth=0, inner_size=0, last_node=False, usedforsecurity=True):
        m = self.MAX_DIGEST_SIZE
        digest_size = m if digest_size is None else digest_size
        if not 1 <= digest_size <= m:
            raise ValueError(f"digest_size must be between 1 and {m} bytes")
        for v, n, k in (salt, self.SALT_SIZE, "salt"), (person, self.PERSON_SIZE, "person"), (key, self.MAX_KEY_SIZE, "key"):
            if len(v) > n:
                raise ValueError(f"maximum {k} length is {n} bytes")
        self.digest_size, self._last = digest_size, last_node
        k = self.SALT_SIZE
        self._p = (bytes([digest_size, len(key), fanout, depth]) + leaf_size.to_bytes(4, "little") + node_offset.to_bytes(m // 8, "little")
                   + bytes([node_depth, inner_size]) + b"\0" * (14 if m == 64 else 0) + bytes(salt).ljust(k, b"\0") + bytes(person).ljust(k, b"\0"))
        self._b = bytearray(bytes(key).ljust(self.block_size, b"\0") if key else b"")
        self.update(data)

    def update(self, data):
        if isinstance(data, str):
            raise TypeError("Strings must be encoded before hashing")
        self._b += data

    def copy(self):
        r = object.__new__(type(self))
        r.digest_size, r._last, r._p, r._b = self.digest_size, self._last, self._p, bytearray(self._b)
        return r

    def digest(self):
        return _blake2(self.MAX_DIGEST_SIZE == 64, self._p, bytes(self._b), self._last)

    def hexdigest(self):
        return self.digest().hex()


class blake2b(_Blake2):
    name, block_size = "blake2b", 128
    MAX_DIGEST_SIZE = MAX_KEY_SIZE = 64
    SALT_SIZE = PERSON_SIZE = 16


class blake2s(_Blake2):
    name, block_size = "blake2s", 64
    MAX_DIGEST_SIZE = MAX_KEY_SIZE = 32
    SALT_SIZE = PERSON_SIZE = 8


def new(name, data=b"", *, usedforsecurity=True):
    if name.lower() in ("blake2b", "blake2s"):
        return (blake2b if name.lower() == "blake2b" else blake2s)(data)
    n = name.lower().replace("-", "_")
    if n not in _ALG:
        n = n.replace("_", "")
    if n not in _ALG:
        raise ValueError(f"unsupported hash type {name}")
    return (_Shake if n.startswith("shake") else _Hash)(n, data)


def _ctor(name):
    def f(data=b"", *, usedforsecurity=True):
        return (_Shake if name.startswith("shake") else _Hash)(name, data)
    f.__name__ = f.__qualname__ = "openssl_" + name
    return f


for _n in _ALG:
    globals()[_n] = _ctor(_n)


def file_digest(fileobj, digest, /):
    h = new(digest) if isinstance(digest, str) else digest()
    h.update(fileobj.read())
    return h


def pbkdf2_hmac(hash_name, password, salt, iterations, dklen=None):
    import hmac
    n = _ALG[hash_name][0]
    dklen = dklen or n
    out = b""
    i = 1
    while len(out) < dklen:
        u = hmac.digest(password, salt + i.to_bytes(4, "big"), hash_name)
        t = int.from_bytes(u, "big")
        for _ in range(iterations - 1):
            u = hmac.digest(password, u, hash_name)
            t ^= int.from_bytes(u, "big")
        out += t.to_bytes(n, "big")
        i += 1
    return out[:dklen]


def scrypt(password, *, salt, n, r, p, maxmem=0, dklen=64):
    if n < 2 or n & (n - 1):
        raise ValueError("n must be a power of 2.")
    if 128 * r * (n + p + 2) > (maxmem or 32 << 20):
        raise ValueError("Invalid parameter combination for n, r, p, maxmem.")
    k = 128 * r
    b = pbkdf2_hmac("sha256", password, salt, 1, p * k)
    b = b"".join(_romix(b[i:i + k], n, r) for i in range(0, len(b), k))
    return pbkdf2_hmac("sha256", password, b, 1, dklen)
