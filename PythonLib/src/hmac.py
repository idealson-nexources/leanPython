"""Keyed hashing for message authentication."""
import hashlib as _h


class HMAC:
    def __init__(self, key, msg=None, digestmod=""):
        if not isinstance(key, (bytes, bytearray)):
            raise TypeError(f"key: expected bytes or bytearray, but got {type(key).__name__!r}")
        if not digestmod:
            raise TypeError("Missing required argument 'digestmod'.")
        self._new = (lambda d=b"": _h.new(digestmod, d)) if isinstance(digestmod, str) else digestmod.new if hasattr(digestmod, "new") else digestmod
        i = self._new()
        self.digest_size, self.block_size = i.digest_size, i.block_size
        self.name = "hmac-" + i.name
        if len(key) > i.block_size:
            key = self._new(key).digest()
        key = bytes(key).ljust(i.block_size, b"\0")
        self._outer = self._new(bytes(b ^ 0x5C for b in key))
        self._inner = self._new(bytes(b ^ 0x36 for b in key))
        if msg is not None:
            self.update(msg)

    def update(self, msg):
        self._inner.update(msg)

    def digest(self):
        o = self._outer.copy()
        o.update(self._inner.digest())
        return o.digest()

    def hexdigest(self):
        return self.digest().hex()

    def copy(self):
        c = object.__new__(HMAC)
        c.__dict__.update(self.__dict__)
        c._inner = self._inner.copy()
        return c


def new(key, msg=None, digestmod=""):
    return HMAC(key, msg, digestmod)


def digest(key, msg, digest):
    return HMAC(key, msg, digest).digest()


def compare_digest(a, b):
    if isinstance(a, str) != isinstance(b, str):
        raise TypeError("unsupported operand types(s) or combination of types")
    return a == b
