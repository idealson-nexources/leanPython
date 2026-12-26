# hashes that CPython has from OpenSSL, and the names that OpenSSL gives to all of them
import hashlib, hmac, pickle
for n in "SHA256 SHA-256 sha-256 SHA2-256 sha2-512/256 SHA512/256 SHA2-512/224 RSA-SHA256 RSA-MD5 RSA-SM3 ripemd RIPEMD-160 rmd160 RSA-RIPEMD160 ripemd160WithRSA MD5-SHA1 SSL3-MD5 ssl3-sha1 SHA3-256 SHAKE256 SHAKE-256 shake128 BLAKE2b512 BLAKE2S-256 BLAKE2B-512 2.16.840.1.101.3.4.2.1 1.3.36.3.2.1 KECCAK-256 SHA2-256/192 SHA-1 SHA1 sha512-256WithRSAEncryption sha256WithRSAEncryption md5WithRSAEncryption sm3WithRSAEncryption id-sha3-256 RSA-SHA512/256 RSA-SHA3-256 sha3_256 blake2b ".split():
    try: h = hashlib.new(n, b"abc"); print(n, h.name, h.digest_size, h.block_size, h.hexdigest(*([5] if not h.digest_size else [])))
    except Exception as e: print(n, type(e).__name__, e)
for n in "sha512_224 sha512_256 sm3 md5-sha1 ripemd160".split():
    for k in 0, 1, 55, 56, 63, 64, 65, 111, 112, 119, 120, 128, 1000, 100000:
        h = hashlib.new(n); h.update(b"x" * k); a = h.hexdigest(); h2 = h.copy(); h2.update(b"y" * 3); print(n, k, a, h2.hexdigest())
    print(hmac.new(b"key", b"msg", n).hexdigest(), hmac.digest(b"k" * 300, b"msg", n).hex(), hashlib.pbkdf2_hmac(n, b"pw", b"salt", 10).hex(), hmac.new(b"", b"", n).name)
    try: pickle.dumps(h)
    except TypeError as e: print(e)
    print(repr(h)[:20], hashlib.file_digest(open("/dev/null", "rb"), n).hexdigest())
print(sorted(hashlib.algorithms_available), sorted(hashlib.algorithms_guaranteed) == sorted(hashlib.algorithms_available - {"md5-sha1", "ripemd160", "sha512_224", "sha512_256", "sm3"}))
