# names of algorithms that are wrong: unknown, with a NUL, with a surrogate, of another type
import _hashlib, hashlib, hmac
calls = {
    "hashlib.new": hashlib.new,
    "_hashlib.new": _hashlib.new,
    "hmac_new": lambda n: _hashlib.hmac_new(b"k", b"m", n),
    "hmac.new": lambda n: hmac.new(b"k", b"m", n),
    "hmac.digest": lambda n: hmac.digest(b"k", b"m", n),
    "hmac_digest": lambda n: _hashlib.hmac_digest(b"k", b"m", n),
    "pbkdf2_hmac": lambda n: hashlib.pbkdf2_hmac(n, b"a", b"b", 1),
    "openssl constructor": lambda n: _hashlib.hmac_digest(b"k", b"m", _hashlib.openssl_sha1 if n == "nope" else len),
}
for what, f in calls.items():
    for n in "nope", "a\0b", "sha256\0", "sha256\0x", "\0", "", "\ud800", "sha256\ud800", "\U0010f800", 3, None:
        try:
            r = f(n)
            print(what, ascii(n), type(r).__name__, r.hex() if type(r) is bytes else r.name)
        except Exception as e:
            print(what, ascii(n), type(e).__name__, ascii(str(e)))
