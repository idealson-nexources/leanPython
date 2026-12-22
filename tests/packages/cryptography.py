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
print("ok cryptography")
