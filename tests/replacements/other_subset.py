"""The replacements of cryptography, pycryptodome's keccak, prometheus_client, httpx and aiohttp (one process, `PythonLib/src`), and `raises` and `approx`
of pytest, compared with the packages. `other_subset.out` is what CPython 3.12 prints with cryptography 51.0.1, pycryptodome 4.8.0, prometheus_client 0.27.0,
httpx 0.29.0, aiohttp 3.14.5 and pytest 9.2.0 from PyPI: a digest of each result, or the result itself with `-v`; of an error only its type.

The replacements may refuse what the packages accept, but only with NotImplementedError: `tests/replacements.sh` counts these lines and compares all others."""
import asyncio
import datetime
import hashlib
import logging
import random
import re
import sys

import httpx
import prometheus_client as prom
import pytest
from aiohttp import web
from Crypto.Hash import keccak
from cryptography import x509
from cryptography.hazmat.primitives import hashes, serialization as ser
from cryptography.hazmat.primitives.asymmetric import ec
from cryptography.hazmat.primitives.asymmetric.utils import Prehashed, decode_dss_signature, encode_dss_signature
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
from cryptography.hazmat.primitives.ciphers.aead import AESGCM
from cryptography.x509.oid import NameOID

verbose = "-v" in sys.argv
R = random.Random(7)
count = 0


def show(name, text):
    global count
    count += 1
    print(f"{count} {name}" if verbose else count, "=>", text)


def digest(value):
    r = re.sub(r"(_created(?:\{[^}]*\})? )[0-9.e+]+", r"\1T", repr(value))
    return r if verbose else hashlib.sha256(r.encode()).hexdigest()[:12]


def error(e):
    return f"not implemented: {e}" if isinstance(e, NotImplementedError) else type(e).__name__


def case(name, f, *args, **kw):
    try:
        text = digest(f(*args, **kw))
    except (Exception, pytest.fail.Exception) as e:
        text = error(e)
    show(name, text)


# ------------------------------------------------------------------ hashes and ciphers
def hash_twice(algorithm):
    h = hashes.Hash(algorithm)
    h.update(b"abc")
    other = h.copy()
    h.update(b"d")
    return algorithm.name, algorithm.digest_size, algorithm.block_size, h.finalize(), other.finalize()


def after_end(make, *then):
    x = make()
    x.finalize()
    return getattr(x, then[0])(*then[1:])


for name in "SHA1", "SHA256", "SHA384", "SHA512", "SHA3_256":
    case(name, lambda: hash_twice(getattr(hashes, name)()))
for then in ("finalize",), ("update", b"a"), ("copy",):
    case(f"hash, {then[0]} after the end", after_end, lambda: hashes.Hash(hashes.SHA256()), *then)
case("hash of a name", hashes.Hash, "sha256")
for size in 0, 1, 15, 16, 24, 32, 33:
    key, nonce = R.randbytes(size), R.randbytes(16)
    for n in 0, 1, 16, 17, 100:
        data = R.randbytes(n)

        def parts():
            e = Cipher(algorithms.AES(key), modes.CTR(nonce)).encryptor()
            return e.update(data), e.update(data[:7]), e.finalize()
        case(f"AES-CTR {size} {n}", parts)
    for length in 12, 8, 7, 16, 60, 128, 129:
        nonce, extra = R.randbytes(length), R.randbytes(length // 3)
        case(f"AES-GCM {size} {length}", lambda: AESGCM(key).encrypt(nonce, data, extra))
        case(f"AES-GCM {size} {length} None", lambda: AESGCM(key).encrypt(nonce, data[:n // 3], None))
        case(f"AES-GCM {size} {length} back", lambda: AESGCM(key).decrypt(nonce, AESGCM(key).encrypt(nonce, data, extra), extra))
        case(f"AES-GCM {size} {length} wrong", lambda: AESGCM(key).decrypt(nonce, AESGCM(key).encrypt(nonce, data, extra), b"other"))
for size in 0, 8, 15, 17:
    case(f"nonce of CTR {size}", lambda: Cipher(algorithms.AES(bytes(16)), modes.CTR(bytes(size))).encryptor().update(b"abc"))
for then in ("finalize",), ("update", b"a"):
    case(f"CTR, {then[0]} after the end", after_end, Cipher(algorithms.AES(bytes(16)), modes.CTR(bytes(16))).encryptor, *then)
case("CTR, the counter wraps around", lambda: Cipher(algorithms.AES(bytes(16)), modes.CTR(b"\xff" * 16)).encryptor().update(bytes(48)))
for bits in 100, 128, 192, 256:
    case(f"AESGCM.generate_key {bits}", lambda: len(AESGCM.generate_key(bits)))
for bits in 224, 256, 384, 512, 128, 255, None:
    for data in b"", b"abc", b"x" * 135, b"x" * 136, b"x" * 137, b"y" * 500:
        case(f"keccak {bits} {len(data)}", lambda: keccak.new(digest_bits=bits, data=data).hexdigest())


def keccak_goes_on(allowed):
    h = keccak.new(digest_bits=256, update_after_digest=allowed)
    h.update(b"a")
    return h.hexdigest(), h.hexdigest(), h.update(b"b").hexdigest()


for allowed in True, False:
    case(f"keccak, update after digest {allowed}", keccak_goes_on, allowed)
case("keccak, both sizes", lambda: keccak.new(digest_bytes=32, digest_bits=256))

# ------------------------------------------------------------------ elliptic curves
for r, s in (1, 1), (0, 0), (127, 128), (2**255, 2**256 - 1), (2**600, 1), (-1, 1), (1, "a"):
    case(f"signature {r} {s}", lambda: (encode_dss_signature(r, s), decode_dss_signature(encode_dss_signature(r, s))))
for text in ("", "30", "3000", "3006020101020101", "3006020101020102", "300602010102010100", "30070201010202007f", "300702010102020080", "3006020181020101",
             "308106020101020101", "3006020101030101", "300702020001020101"):
    case("signature " + text, lambda: decode_dss_signature(bytes.fromhex(text)))
curves = ec.SECP256K1(), ec.SECP256R1()
for curve in curves:
    name = curve.name
    for d in 1, 2, 3, 2**200 + 5, 0, -1, 2**256, "a", 1.5:
        key = lambda: ec.derive_private_key(d, curve)
        case(f"{name} {d}", lambda: (key().private_numbers().private_value, key().public_key().public_numbers().x, key().public_key().public_numbers().y, key().key_size))
        for f in "SubjectPublicKeyInfo", "PKCS1", "OpenSSH", "Raw", "CompressedPoint", "UncompressedPoint":
            for e in "PEM", "DER", "X962" if "Point" in f else "Raw":
                case(f"{name} {d} public {f} {e}", lambda: key().public_key().public_bytes(getattr(ser.Encoding, e), getattr(ser.PublicFormat, f)))
        for f in "PKCS8", "TraditionalOpenSSL":
            for e in "PEM", "DER":
                case(f"{name} {d} private {f} {e}", lambda: key().private_bytes(getattr(ser.Encoding, e), getattr(ser.PrivateFormat, f), ser.NoEncryption()))
    key, other = ec.derive_private_key(12345, curve), ec.derive_private_key(98765, curve)
    case(f"{name} ECDH", lambda: key.exchange(ec.ECDH(), other.public_key()))
    case(f"{name} ECDH, other curve", lambda: key.exchange(ec.ECDH(), ec.derive_private_key(5, curves[curve is curves[0]]).public_key()))
    for algorithm in hashes.SHA1(), hashes.SHA256(), hashes.SHA384(), hashes.SHA512():
        method, zeros = ec.ECDSA(algorithm), bytes(algorithm.digest_size)
        case(f"{name} deterministic {algorithm.name}", lambda: key.sign(b"m", ec.ECDSA(algorithm, deterministic_signing=True)))
        case(f"{name} verify {algorithm.name}", lambda: key.public_key().verify(key.sign(b"m", method), b"m", method))
        case(f"{name} verify {algorithm.name}, other data", lambda: key.public_key().verify(key.sign(b"m", method), b"n", method))
        case(f"{name} verify {algorithm.name}, other key", lambda: other.public_key().verify(key.sign(b"m", method), b"m", method))
        case(f"{name} hash given {algorithm.name}", lambda: key.public_key().verify(key.sign(zeros, ec.ECDSA(Prehashed(algorithm))), zeros, ec.ECDSA(Prehashed(algorithm))))
        case(f"{name} hash too short {algorithm.name}", lambda: key.sign(b"abc", ec.ECDSA(Prehashed(algorithm))))
    short, long = [key.public_key().public_bytes(ser.Encoding.X962, f) for f in (ser.PublicFormat.CompressedPoint, ser.PublicFormat.UncompressedPoint)]
    for data in (short, long, b"", b"\0", b"\5" + bytes(32), b"\4" + bytes(64), b"\2" + bytes(32), b"\2" + b"\xff" * 32, b"\3" + bytes(31) + b"\1", short + b"a", long[:-1],
                 b"\6" + long[1:]):
        case(f"{name} point {data.hex()}", lambda: ec.EllipticCurvePublicKey.from_encoded_point(curve, data).public_numbers().y)
    public = key.public_key().public_bytes(ser.Encoding.DER, ser.PublicFormat.SubjectPublicKeyInfo)
    private = key.private_bytes(ser.Encoding.DER, ser.PrivateFormat.PKCS8, ser.NoEncryption())
    for data in public, private, public + b"x", public[:-3], private + b"x", private[:-3], b"garbage", b"":
        case(f"{name} load public {data.hex()}", lambda: ser.load_der_public_key(data) == key.public_key())
        case(f"{name} load private {data.hex()}", lambda: ser.load_der_private_key(data, None).private_numbers() == key.private_numbers())
    case(f"{name} point not on the curve", lambda: ec.EllipticCurvePublicNumbers(1, 2, curve).public_key())
    case(f"{name} numbers that do not match", lambda: ec.EllipticCurvePrivateNumbers(5, key.public_key().public_numbers()).private_key())

# ------------------------------------------------------------------ certificates
for oid in NameOID.COMMON_NAME, NameOID.ORGANIZATION_NAME, NameOID.COUNTRY_NAME, NameOID.LOCALITY_NAME, x509.ObjectIdentifier("1.2.840.113549.1.9.1"):
    for text in "FR", "abc", 'a,b+c="d"\\', "é", " a ", "", "#x", "x" * 70, "a;b<c>", 5:
        case(f"name {text!r}", lambda: (x509.NameAttribute(oid, text).rfc4514_string(), x509.Name([x509.NameAttribute(oid, text)]).public_bytes()))
for text in "1.2.3", "2.5.29.14", "1", "a.b", "1.2.840.113549", "2.999.1", "0.39.1", "3.1.2", "1.40.1", "":
    case(f"identifier {text!r}", lambda: x509.ObjectIdentifier(text).dotted_string)
for args in (True, -1), (True, "a"), (False, 1), (1, None), (True, 3):
    case(f"BasicConstraints{args}", lambda: repr(x509.BasicConstraints(*args)))
key = ec.derive_private_key(5, ec.SECP256R1())
names = x509.Name([x509.NameAttribute(NameOID.COUNTRY_NAME, "FR"), x509.NameAttribute(NameOID.COMMON_NAME, "a"), x509.NameAttribute(NameOID.COMMON_NAME, "b")])
own = x509.UnrecognizedExtension(x509.ObjectIdentifier("1.3.6.1.4.1.53594.1.1"), b"\x01\x02")
day = datetime.datetime


def certificate(key=key, serial=7, before=day(2024, 1, 2, 3, 4, 5, 99), after=day(2060, 1, 1), extensions=((own, False),), signer=None, algorithm=hashes.SHA256()):
    b = x509.CertificateBuilder().subject_name(names).issuer_name(names).public_key(key.public_key()).serial_number(serial).not_valid_before(before).not_valid_after(after)
    for extension, critical in extensions:
        b = b.add_extension(extension, critical=critical)
    c = b.sign(signer or key, algorithm)
    d = x509.load_pem_x509_certificate(c.public_bytes(ser.Encoding.PEM))
    return (c == d, d.tbs_certificate_bytes, d.serial_number, d.not_valid_before_utc, d.not_valid_after_utc, d.version, d.signature_hash_algorithm.name, repr(d),
            [(e.oid.dotted_string, e.critical, e.value) for e in d.extensions], d.subject.rfc4514_string(), d.public_key() == key.public_key(), d.verify_directly_issued_by(d))


for extensions in ([], [(own, True)], [(x509.BasicConstraints(True, None), True)], [(x509.BasicConstraints(True, 0), True)], [(x509.BasicConstraints(True, 300), False)],
                   [(x509.BasicConstraints(False, None), False)], [(x509.SubjectKeyIdentifier.from_public_key(key.public_key()), False), (own, True)], [(own, False), (own, False)]):
    case(f"certificate {extensions}", certificate, extensions=extensions)
for serial in 0, -1, 1, 127, 128, 2**64, 2**158, 2**159, 2**160, "a":
    case(f"certificate {serial}", certificate, serial=serial)
for before in (day(1949, 1, 1), day(1950, 1, 1), day(1970, 1, 1), day(2049, 12, 31, 23, 59, 59), day(2050, 1, 1), day(2061, 1, 1), day(2060, 1, 1), datetime.date(2024, 1, 1), "x",
               day(2024, 5, 5, 1, 2, 3, tzinfo=datetime.timezone(datetime.timedelta(hours=2)))):
    case(f"certificate {before}", certificate, before=before)
for other in {"key": ec.derive_private_key(6, ec.SECP256K1())}, {"signer": ec.derive_private_key(6, ec.SECP256R1())}, {"algorithm": hashes.SHA384()}, {"algorithm": hashes.SHA512()}:
    case(f"certificate {[*other]}", certificate, **other)

# ------------------------------------------------------------------ prometheus_client
def metrics(make, use=lambda m: None):
    registry = prom.CollectorRegistry()
    use(make(registry))
    return prom.generate_latest(registry)


for kind in prom.Counter, prom.Gauge, prom.Histogram, prom.Summary:
    name = kind.__name__
    value = lambda m, v: (m.inc if kind is prom.Counter else m.set if kind is prom.Gauge else m.observe)(v)
    for n in "a", "a_total", "a_created", "a_sum", "a_bucket", "9a", "a b", "a-b", "a:b", "", "é", "__a", "total", "_total":
        case(f"{name} {n!r}", metrics, lambda r: kind(n, "doc", registry=r))
    for doc in "", "a\nb", 'q"q', "back\\slash", "é":
        case(f"{name} doc {doc!r}", metrics, lambda r: kind("a", doc, registry=r))
    for labels in ["x"], ["x", "y"], "xy", ["x", "x"], ["9"], ["__a"], ["a b"], ["le"], ["quantile"], [""], []:
        case(f"{name} labels {labels}", metrics, lambda r: kind("a", "d", labels, registry=r))
    for kw in {"namespace": "n"}, {"subsystem": "s"}, {"unit": "seconds"}, {"namespace": "n", "subsystem": "s", "unit": "u"}, {"unit": "a"}, {"other": 1}:
        case(f"{name} {kw}", metrics, lambda r: kind("a", "d", registry=r, **kw))
    for v in 1, 0, 2.5, 1e20, 1e16, 123456789, 1000000, 0.1, 1e-9, float("inf"), float("nan"), -1, "a", None:
        case(f"{name} value {v}", metrics, lambda r: kind("a", "d", registry=r), lambda m: (value(m, v), value(m, v)))
    for text in "p", 'q"q', "a\nb", "a\\b", "é", 1, None, 1.5, True, "":
        case(f"{name} label {text!r}", metrics, lambda r: kind("a", "d", ["x"], registry=r), lambda m: value(m.labels(text), 1))
    for args, kw in (("p", "q"), {}), (("p",), {}), ((), {"x": 1, "y": 2}), ((), {"x": 1}), ((), {"y": 2, "x": 1}), (("p",), {"y": 1}), ((), {}), (("p", "q", "r"), {}):
        case(f"{name} labels{args}{kw}", metrics, lambda r: kind("a", "d", ["x", "y"], registry=r), lambda m: value(m.labels(*args, **kw), 1))
    case(f"{name} without its label", metrics, lambda r: kind("a", "d", ["x"], registry=r), lambda m: value(m, 1))
    case(f"{name} labels that are not there", metrics, lambda r: kind("a", "d", registry=r), lambda m: m.labels("a"))
    case(f"{name} several", metrics, lambda r: kind("a", "d", ["x", "y"], registry=r), lambda m: [value(m.labels(i, j), i + j) for i in (3, 1) for j in (2, 1)])
    case(f"{name} remove", metrics, lambda r: kind("a", "d", ["x"], registry=r), lambda m: (m.labels("a"), m.labels("b"), m.remove("a")))
    for kind2 in prom.Counter, prom.Gauge, prom.Histogram, prom.Summary:
        for n in "a", "a_total", "a_sum", "a_created", "a_bucket", "b":
            case(f"{name} and {kind2.__name__} {n}", metrics, lambda r: (kind("a", "d", registry=r), kind2(n, "d", registry=r)))
for buckets in [1, 2, 3], [3, 2], [], [1], (.1, .5), [1, float("inf")], [1, 1], ["1", "2"], [-1, 0, 1], [1e-9, 1e9], [float("inf")]:
    case(f"buckets {buckets}", metrics, lambda r: prom.Histogram("a", "d", registry=r, buckets=buckets), lambda m: [m.observe(x) for x in (0, 1, 1.5, 2, 99)])

# the numbers as programs read them, without the text
g, c, h, m = (kind("a", "d", registry=prom.CollectorRegistry()) for kind in (prom.Gauge, prom.Counter, prom.Histogram, prom.Summary))
case("gauge's number", lambda: [g._value.get(), g.set(3), g._value.get(), g.inc(), g.dec(5), g._value.get(), g._value.set(7), g._value.inc(1), g._value.get()])
case("counter's number", lambda: [c._value.get(), c.inc(), c.inc(2.5), c._value.get(), c.reset(), c._value.get()])
case("histogram's numbers", lambda: [h.observe(x) for x in (0, .3, 99)] + [h._sum.get(), h._upper_bounds, [b.get() for b in h._buckets]])
case("summary's numbers", lambda: [m.observe(2), m.observe(3), m._count.get(), m._sum.get()])
labelled = prom.Gauge("b", "d", ["x"], registry=prom.CollectorRegistry())
case("number of a label", lambda: [labelled.labels("p").set(4), labelled.labels("p")._value.get(), labelled.labels("q")._value.get(), hasattr(labelled, "_value")])


# ------------------------------------------------------------------ httpx and aiohttp
async def echo(request):
    body = await request.read()
    return web.json_response({"method": request.method, "path": request.path, "query": dict(request.query), "match": dict(request.match_info), "body": body.decode("latin1"),
                              "type": request.headers.get("Content-Type"), "x-a": request.headers.get("x-a")})


def raises(e):
    raise e


answers = {
    "text": lambda: web.Response(text="é"), "body": lambda: web.Response(body=b"\0\xff"), "html": lambda: web.Response(body=b"x", content_type="text/html"),
    "nothing": lambda: web.Response(status=204), "not found": lambda: web.Response(status=404, text="no", headers={"X-B": "1"}), "created": lambda: web.json_response([1], status=201),
    "json": lambda: web.json_response({"a": "é"}, headers={"X-C": "2"}), "404": lambda: raises(web.HTTPNotFound()), "404 why": lambda: raises(web.HTTPNotFound(reason="why")),
    "503": lambda: raises(web.HTTPServiceUnavailable(reason="busy")), "400": lambda: raises(web.HTTPBadRequest(text="bad")), "fault": lambda: raises(ValueError("x")),
    "None": lambda: None, "xml": lambda: web.Response(text="a", content_type="application/xml"), "latin-1": lambda: web.Response(text="é", charset="latin-1"),
    "redirect": lambda: web.Response(status=302, headers={"Location": "/text"}), "empty": lambda: web.Response(), "empty text": lambda: web.Response(text=""),
    "body text": lambda: web.Response(body="é"), "body json": lambda: web.Response(body='{"a": 1}', content_type="application/json"),
    "body charset": lambda: web.Response(body="é", content_type="text/html", charset="latin-1"),
    "css": lambda: web.Response(text="a", headers={"Content-Type": "text/css"})}
requests = [
    ("get", "/echo?a=1&b=x%20y", {}), ("get", "/echo", {"params": {"a": 1, "b": "é &"}}), ("get", "/echo?z=1", {"params": {"a": 1}}), ("get", "/echo", {"params": [("a", 1), ("a", 2)]}),
    ("get", "/echo", {"params": {"a": True, "b": None}}), ("get", "/echo", {"headers": {"X-A": "v"}}), ("post", "/echo", {"json": {"a": [1, "é"]}}), ("post", "/echo", {"data": {"a": "b c"}}),
    ("post", "/echo", {"data": {"a": ["1", "2"]}}), ("post", "/echo", {"content": b"raw"}), ("post", "/echo", {"content": "é"}), ("post", "/echo", {}), ("get", "/in/x/y%20z", {}),
    ("get", "/in/x", {}), ("get", "/in/x/", {}), ("post", "/text", {}), ("get", "/no", {}), ("get", "", {}), ("get", "/echo/", {}), ("get", "/echo#x", {}), ("get", "/echo", {"timeout": 5}),
    ("get", "/echo", {"auth": ("a", "b")}), ("get", "/echo", {"cookies": {"a": "b"}}), ("get", "/redirect", {"follow_redirects": True})]


async def talk():
    app = web.Application()
    app.add_routes([web.get("/echo", echo), web.post("/echo", echo), web.get("/in/{a}/{b}", echo)])
    for name, answer in answers.items():
        async def handler(request, answer=answer):
            return answer()
        app.router.add_get("/" + name.replace(" ", "-"), handler)
    runner = web.AppRunner(app)
    await runner.setup()
    await web.TCPSite(runner, "127.0.0.1", 18473).start()
    at = "http://127.0.0.1:18473"
    for method, url, kw in [("get", "/" + name.replace(" ", "-"), {}) for name in answers] + requests + [("get", "http://127.0.0.1:1/", {}), ("get", "ftp://x/", {})]:
        try:
            async with httpx.AsyncClient() as client:
                r = await getattr(client, method)(url if "//" in url else at + url, **kw)
            text = digest((r.status_code, r.text, r.content, sorted((k, v) for k, v in r.headers.items() if k not in ("date", "server")), r.is_success))
        except Exception as e:
            text = error(e)
        show(f"{method} {url} {kw}", text)
    async with httpx.AsyncClient(base_url=at + "/in", headers={"X-A": "base"}) as client:
        for url in "/x/y", "x/y":
            show(f"base_url {url}", digest((await client.get(url)).json()))
    await runner.cleanup()


logging.disable()
asyncio.run(talk())
for status in 200, 301, 404, 500:
    def checked():
        try:
            return repr(httpx.Response(status, request=httpx.Request("GET", "http://a/")).raise_for_status())
        except httpx.HTTPStatusError as e:
            return str(e)
    case(f"raise_for_status {status}", checked)

# ------------------------------------------------------------------ pytest
class Own(ValueError):
    pass


def caught(expected, e, match):
    with pytest.raises(expected, match=match) as info:
        if e is not None:
            raise e
    return info.type.__name__, str(info.value), info.typename


for expected in ValueError, (TypeError, ValueError), Own, Exception, KeyError, "a", ():
    for e in ValueError("a.b"), Own("a+b"), KeyError("k"), None, TypeError():
        for match in None, "a", "a.b", "a+b", "^b", "", "'k'":
            case(f"raises {expected} {e!r} {match}", caught, expected, e, match)
values = [0, 1, 1.0, 1 + 1e-7, 1 + 1e-5, 1e-13, 1e-11, -1, float("inf"), float("nan"), "a", None, True, [1, 2], [1, 2 + 1e-7], (1, 2), {"a": 1.0}, {"a": 1 + 1e-7}, {"b": 1}, 1 + 0j,
          1 + 1e-7j, 10**20, 10**20 + 1, 10**15, {1, 2}, [[1]], [None, "a"], (1,)]
for a in values:
    case(f"approx {a}", lambda: repr(pytest.approx(a)))
    for b in values:
        case(f"approx {a} {b}", lambda: (a == pytest.approx(b), pytest.approx(a) == b, a != pytest.approx(b)))
for kw in {"abs": .1}, {"rel": .1}, {"abs": .1, "rel": 1e-3}, {"abs": -1}, {"rel": -1}, {"nan_ok": True}, {"abs": 0}, {"rel": 0}:
    for a, b in (1, 1.05), (1, 1.2), (100, 105), (0, .05), (float("nan"), float("nan")), (1, 1):
        case(f"approx {a} {b} {kw}", lambda: (a == pytest.approx(b, **kw), repr(pytest.approx(b, **kw))))
