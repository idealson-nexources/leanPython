"""Hash algorithm descriptors. The primitives of this package are not constant-time."""
import hashlib as _h
from cryptography.exceptions import AlreadyFinalized


class HashAlgorithm:
    pass


def _mk(cls, name, size, block):
    return type(cls, (HashAlgorithm,), {"name": name, "digest_size": size, "block_size": block, "__module__": __name__})


SHA1, SHA256, SHA384, SHA512 = _mk("SHA1", "sha1", 20, 64), _mk("SHA256", "sha256", 32, 64), _mk("SHA384", "sha384", 48, 128), _mk("SHA512", "sha512", 64, 128)
SHA3_256 = _mk("SHA3_256", "sha3-256", 32, None)


class Hash:
    def __init__(self, algorithm, backend=None):
        if not isinstance(algorithm, HashAlgorithm):
            raise TypeError("Expected instance of hashes.HashAlgorithm.")
        self.algorithm, self._o = algorithm, _h.new(algorithm.name.replace("-", "_"))

    def _open(self):
        if self._o is None:
            raise AlreadyFinalized("Context was already finalized.")
        return self._o

    def update(self, data): self._open().update(data)

    def finalize(self):
        r = self._open().digest()
        self._o = None
        return r

    def copy(self):
        r = Hash(self.algorithm)
        r._o = self._open().copy()
        return r
