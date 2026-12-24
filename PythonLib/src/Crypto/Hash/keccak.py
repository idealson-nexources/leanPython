"""Keccak (pre-standard SHA-3 padding), as provided by PyCryptodome."""
from _tools import digest as _digest


class Keccak_Hash:
    def __init__(self, data=None, digest_bytes=32, update_after_digest=False):
        self.digest_size = digest_bytes
        self._b = bytearray(data or b"")
        self._done, self._more = False, update_after_digest

    def update(self, data):
        if self._done and not self._more:
            raise TypeError("You can only call 'digest' or 'hexdigest' on this object")
        self._b += data
        return self

    def digest(self):
        self._done = True
        return _digest(f"keccak_{self.digest_size * 8}", 0, bytes(self._b))

    def hexdigest(self):
        return self.digest().hex()

    def new(self, **kw):
        kw.setdefault("digest_bytes", self.digest_size)
        return new(**kw)


def new(*, data=None, digest_bytes=None, digest_bits=None, update_after_digest=False):
    if digest_bytes is not None and digest_bits is not None:
        raise TypeError("Only one digest parameter must be provided")
    n = digest_bytes or (digest_bits // 8 if digest_bits else None)
    if n is None:
        raise TypeError("Digest size (bits, bytes) not provided")
    if n not in (28, 32, 48, 64):
        raise ValueError("'digest_bytes' must be: 28, 32, 48 or 64")
    if n in (28, 48):
        raise NotImplementedError("Keccak with 224 and 384 bits is not available in LeanPython")
    return Keccak_Hash(data, n, update_after_digest)
