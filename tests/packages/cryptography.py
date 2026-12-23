import datetime
import hashlib

from cryptography import x509
from cryptography.exceptions import InvalidSignature, InvalidTag
from cryptography.fernet import Fernet
from cryptography.hazmat.bindings import _rust
from cryptography.hazmat.primitives import hashes, serialization
from cryptography.hazmat.primitives.asymmetric import ec, ed25519, padding, rsa
from cryptography.hazmat.primitives.ciphers.aead import AESGCM
from cryptography.hazmat.primitives.kdf.pbkdf2 import PBKDF2HMAC
from cryptography.x509.oid import NameOID

assert _rust.__file__.endswith(".so")
f = Fernet(Fernet.generate_key())
assert f.decrypt(f.encrypt(b"secret")) == b"secret"
h = hashes.Hash(hashes.SHA256())
h.update(b"abc")
assert h.finalize().hex().startswith("ba7816bf8f01cfea")
assert PBKDF2HMAC(hashes.SHA1(), 20, b"salt", 2).derive(b"password") == hashlib.pbkdf2_hmac("sha1", b"password", b"salt", 2)
gcm = AESGCM(b"k" * 32)
c = gcm.encrypt(b"n" * 12, b"data", b"more")
assert gcm.decrypt(b"n" * 12, c, b"more") == b"data"
try:
    gcm.decrypt(b"n" * 12, c, b"less")
except InvalidTag:
    pass
else:
    raise AssertionError

key = rsa.generate_private_key(65537, 2048)
s = key.sign(b"m", padding.PKCS1v15(), hashes.SHA256())
key.public_key().verify(s, b"m", padding.PKCS1v15(), hashes.SHA256())
try:
    key.public_key().verify(s, b"n", padding.PKCS1v15(), hashes.SHA256())
except InvalidSignature:
    pass
else:
    raise AssertionError
ed = ed25519.Ed25519PrivateKey.generate()
ed.public_key().verify(ed.sign(b"m"), b"m")

ek = ec.generate_private_key(ec.SECP256R1())
name = x509.Name([x509.NameAttribute(NameOID.COMMON_NAME, "test")])
now = datetime.datetime(2026, 1, 1)
cert = (x509.CertificateBuilder().subject_name(name).issuer_name(name).public_key(ek.public_key()).serial_number(7)
        .not_valid_before(now).not_valid_after(now + datetime.timedelta(days=1))
        .add_extension(x509.SubjectAlternativeName([x509.DNSName("a.example")]), False).sign(ek, hashes.SHA256()))
again = x509.load_pem_x509_certificate(cert.public_bytes(serialization.Encoding.PEM))
assert again == cert and again.serial_number == 7
assert again.extensions.get_extension_for_class(x509.SubjectAlternativeName).value.get_values_for_type(x509.DNSName) == ["a.example"]

# values that are compared with those of CPython
from cryptography.hazmat.primitives import hmac
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305
from cryptography.hazmat.primitives.kdf.hkdf import HKDF
from cryptography.hazmat.primitives.kdf.scrypt import Scrypt

for alg in (hashes.SHA1(), hashes.SHA224(), hashes.SHA384(), hashes.SHA512(), hashes.SHA3_256(), hashes.BLAKE2b(64), hashes.MD5()):
    h = hashes.Hash(alg)
    h.update(b"data")
    print(alg.name, alg.digest_size, h.finalize().hex())
m = hmac.HMAC(b"key", hashes.SHA256())
m.update(b"data")
print(m.finalize().hex(), HKDF(hashes.SHA256(), 20, b"salt", b"info").derive(b"key").hex(), Scrypt(b"salt", 16, 16, 8, 1).derive(b"pw").hex())
print(gcm.encrypt(b"n" * 12, b"data", b"more").hex(), ChaCha20Poly1305(b"k" * 32).encrypt(b"n" * 12, b"data", None).hex())
for mode in (modes.CBC(b"i" * 16), modes.CTR(b"i" * 16), modes.ECB()):
    e = Cipher(algorithms.AES(b"k" * 16), mode).encryptor()
    print(mode.name, (e.update(b"0123456789abcdef" * 2) + e.finalize()).hex())
fixed = ed25519.Ed25519PrivateKey.from_private_bytes(b"s" * 32)
print(fixed.sign(b"m").hex(), fixed.public_key().public_bytes_raw().hex())
ek = ec.derive_private_key(12345, ec.SECP256R1())
n = ek.public_key().public_numbers()
print(n.x, n.y, ek.key_size, ek.curve.name, ek.private_numbers().private_value)
print(ek.private_bytes(serialization.Encoding.PEM, serialization.PrivateFormat.PKCS8, serialization.NoEncryption()).decode())
print(ek.exchange(ec.ECDH(), ec.derive_private_key(99, ec.SECP256R1()).public_key()).hex())
cert = (x509.CertificateBuilder().subject_name(name).issuer_name(name).public_key(fixed.public_key()).serial_number(2**70)
        .not_valid_before(now).not_valid_after(now + datetime.timedelta(days=1)).add_extension(x509.BasicConstraints(True, 2), True)
        .add_extension(x509.KeyUsage(True, False, False, False, False, True, False, False, False), True).sign(fixed, None))
print(cert.public_bytes(serialization.Encoding.DER).hex())
print(cert.fingerprint(hashes.SHA256()).hex(), cert.not_valid_after_utc, cert.serial_number, cert.subject.rfc4514_string(), cert.version, repr(cert))
for x in cert.extensions:
    print(x.critical, x.value)
print("ok cryptography")
