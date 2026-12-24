"""AES-GCM."""
import secrets as _secrets
from cryptography.exceptions import InvalidTag
from cryptography.hazmat.primitives.ciphers import _aes


def _gmul(x, y):
    z = 0
    for i in range(127, -1, -1):
        if y >> i & 1:
            z ^= x
        x = x >> 1 ^ (0xE1 << 120 if x & 1 else 0)
    return z


class AESGCM:
    def __init__(self, key):
        key = bytes(key)
        if len(key) not in (16, 24, 32):
            raise ValueError("AESGCM key must be 128, 192, or 256 bits.")
        self._w = _aes.expand(key)
        self._h = _aes.block(self._w, 0)

    @classmethod
    def generate_key(cls, bit_length):
        if bit_length not in (128, 192, 256):
            raise ValueError("bit_length must be 128, 192, or 256")
        return _secrets.token_bytes(bit_length // 8)

    def _ghash(self, a, c):
        y = 0
        pad = lambda b: b + bytes(-len(b) % 16)
        d = pad(a) + pad(c) + (len(a) * 8).to_bytes(8, "big") + (len(c) * 8).to_bytes(8, "big")
        for i in range(0, len(d), 16):
            y = _gmul(y ^ int.from_bytes(d[i:i + 16], "big"), self._h)
        return y

    def _j0(self, nonce):
        nonce = bytes(nonce)
        if not 8 <= len(nonce) <= 128:
            raise ValueError("Nonce must be between 8 and 128 bytes")
        return int.from_bytes(nonce, "big") << 32 | 1 if len(nonce) == 12 else self._ghash(b"", nonce)

    def _tag(self, j, a, c):
        return (self._ghash(a, c) ^ _aes.block(self._w, j)).to_bytes(16, "big")

    def encrypt(self, nonce, data, associated_data):
        j, a = self._j0(nonce), bytes(associated_data or b"")
        c = _aes.ctr(self._w, j >> 32 << 32 | (j + 1) & 0xFFFFFFFF, bytes(data), 32)
        return c + self._tag(j, a, c)

    def decrypt(self, nonce, data, associated_data):
        j, a, data = self._j0(nonce), bytes(associated_data or b""), bytes(data)
        if len(data) < 16:
            raise InvalidTag
        c, t = data[:-16], data[-16:]
        if self._tag(j, a, c) != t:
            raise InvalidTag
        return _aes.ctr(self._w, j >> 32 << 32 | (j + 1) & 0xFFFFFFFF, c, 32)
