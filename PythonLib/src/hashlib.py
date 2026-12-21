"""Secure hashes."""
from _tools import digest as _digest

_ALG = {"md5": (16, 64), "sha1": (20, 64), "sha224": (28, 64), "sha256": (32, 64), "sha384": (48, 128), "sha512": (64, 128),
        "sha3_224": (28, 144), "sha3_256": (32, 136), "sha3_384": (48, 104), "sha3_512": (64, 72), "shake_128": (0, 168), "shake_256": (0, 136)}
algorithms_guaranteed = algorithms_available = set(_ALG)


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


def new(name, data=b"", *, usedforsecurity=True):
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
