# Keys derived from passwords: results and errors, whatever the version of OpenSSL (or without it)
import hashlib, threading


def show(f, *args, **kwargs):
    try:
        r = f(*args, **kwargs)
        print(len(r), r.hex()[:48])
    except Exception as e:
        print(type(e).__name__, e)


P, K = hashlib.pbkdf2_hmac, hashlib.scrypt
for name in "md5 sha1 sha224 sha256 sha384 sha512 sha3_224 sha3_256 sha3_384 sha3_512 blake2b blake2s SHA256 Sha512 sha3-256 sha2-256".split():
    print(name, end=" ")
    show(P, name, b"password", b"salt", 3)
    show(P, name, b"password", b"salt", 2, 101)
for name in "nope", "", "sha2\0" "56", 5, None:
    show(P, name, b"a", b"b", 1)
show(P, "shake_128", b"password", b"salt", 3, 20)  # never ended
show(P, "sha256", b"", b"", 1)
show(P, "sha256", b"a\0b", b"c\0d", 2, 65)
show(P, "sha256", b"x" * 200, b"y" * 300, 2, 1)
show(P, "sha256", bytearray(b"q"), memoryview(b"zz"), 2)
show(P, hash_name="sha1", password=b"a", salt=b"s", iterations=True, dklen=7)
for rounds in 0, -1, 2**31, 2**70, -2**70, 1.5, "1":
    show(P, "sha256", b"a", b"b", rounds)
for length in 0, -1, 2**31, 2**70, 1.5, "1":
    show(P, "sha256", b"a", b"b", 1, length)
show(P, "sha256", "a", b"b", 1)
show(P, "sha256", b"a", None, 1)
show(P, "sha256", b"a", b"b")
show(P, "nope", b"a", b"b", 0)
show(P, "sha256", b"a", b"b", 200000)

show(K, b"", salt=b"", n=16, r=1, p=1)
show(K, b"password", salt=b"NaCl", n=1024, r=8, p=16)
show(K, b"a\0", salt=b"\0b", n=2, r=1, p=3, dklen=200)
show(K, b"p", salt=b"s", n=2**10, r=8, p=1, maxmem=2**21)
for n, r, p, more in [
    (2**20, 8, 1, {}), (2**10, 8, 1, {"maxmem": 1}), (2**10, 8, 1, {"maxmem": 2**20}), (2**17, 1, 1, {}), (2**16, 1, 1, {}),
    (3, 8, 1, {}), (1, 8, 1, {}), (0, 8, 1, {}), (2, 0, 1, {}), (2, 1, 0, {}), (-2, 1, 1, {}), (2, -1, 1, {}), (2, 1, 2**64, {}), (2**64, 1, 1, {}),
    (2, 1.0, 1, {}), (None, 1, 1, {}), ("2", 1, 1, {}), (3, 1.0, 1, {}), (3, -1, 1, {}), (True, 1, 1, {}),
    (2, 1, 1, {"maxmem": -1}), (2, 1, 1, {"maxmem": 2**31}), (2, 1, 1, {"maxmem": 2**70}), (2, 1, 1, {"maxmem": 1.0}),
    (2, 1, 1, {"dklen": 0}), (2, 1, 1, {"dklen": -1}), (2, 1, 1, {"dklen": 2**31}), (2, 1, 1, {"dklen": None}),
]:
    print(n, r, p, more, end=" ")
    show(K, b"p", salt=b"s", n=n, r=r, p=p, **more)
show(K, b"p")
show(K, b"p", salt=b"s")
show(K, b"p", salt=b"s", n=2)
show(K, b"p", salt=b"s", n=2, r=1)
show(K, "p", salt=b"s", n=2, r=1, p=1)
show(K, b"p", salt="s", n=2, r=1, p=1)
show(K, b"p", salt=None, n=2, r=1, p=1)

# other threads run while a key is made
got = {}
threads = [threading.Thread(target=lambda i=i: got.__setitem__(i, P("sha512", b"p%d" % i, b"salt", 20000).hex()[:16])) for i in range(4)]
for t in threads:
    t.start()
for t in threads:
    t.join()
print(sorted(got.items()))
