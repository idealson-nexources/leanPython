"""Cryptographically strong random numbers."""
import _os
import random as _random
from hmac import compare_digest

DEFAULT_ENTROPY = 32
SystemRandom = _random.SystemRandom
_sys = SystemRandom()
randbits = _sys.getrandbits
choice = _sys.choice


def randbelow(n):
    if n <= 0:
        raise ValueError("Upper bound must be positive.")
    return _sys._randbelow(n)


def token_bytes(n=None):
    return _os.urandom(DEFAULT_ENTROPY if n is None else n)


def token_hex(n=None):
    return token_bytes(n).hex()


def token_urlsafe(n=None):
    import base64
    return base64.urlsafe_b64encode(token_bytes(n)).rstrip(b"=").decode("ascii")
