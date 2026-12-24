"""Symmetric ciphers (AES-CTR)."""
from cryptography.exceptions import AlreadyFinalized, UnsupportedAlgorithm
from cryptography.hazmat.primitives.ciphers import _aes, algorithms, modes


class CipherContext:
    def __init__(self, key, nonce):
        self._w, self._n, self._buf, self._done = _aes.expand(key), int.from_bytes(nonce, "big"), 0, False

    def update(self, data):
        if self._done:
            raise AlreadyFinalized("Context was already finalized.")
        data = bytes(data)
        k = self._buf % 16
        r = _aes.ctr(self._w, (self._n + self._buf // 16) % (1 << 128), bytes(k) + data)[k:]
        self._buf += len(data)
        return r

    def finalize(self):
        if self._done:
            raise AlreadyFinalized("Context was already finalized.")
        self._done = True
        return b""


class Cipher:
    def __init__(self, algorithm, mode, backend=None):
        if not isinstance(mode, modes.CTR):
            raise UnsupportedAlgorithm("LeanPython only provides AES in CTR mode")
        self.algorithm, self.mode = algorithm, mode

    def encryptor(self): return CipherContext(self.algorithm.key, self.mode.nonce)
    decryptor = encryptor
