"""Keccak (pre-standard SHA-3 padding), as provided by PyCryptodome."""
from _tools import digest as _digest


class Keccak_Hash:
    def __init__(self, data=None, digest_bytes=32, update_after_digest=False):
        self.digest_size = digest_bytes
        self._b = bytearray(data or b"")
        self._done = False

    def update(self, data):
        self._b += data
        return self

    def digest(self):
        return _digest(f"keccak_{self.digest_size * 8}", 0, bytes(self._b))

    def hexdigest(self):
        return self.digest().hex()

    def new(self, **kw):
        kw.setdefault("digest_bytes", self.digest_size)
        return new(**kw)


def new(*, data=None, digest_bytes=None, digest_bits=None, update_after_digest=False):
    n = digest_bytes or (digest_bits // 8 if digest_bits else None)
    if n is None:
        raise TypeError("Digest size (bits, bytes) not provided")
    if n not in (28, 32, 48, 64):
        raise ValueError("'digest_bytes' must be: 28, 32, 48 or 64")
    return Keccak_Hash(data, n, update_after_digest)
