"""Elliptic curve keys and ECDSA. For running specifications and tests, not for protecting secrets: nothing here is constant-time."""
import base64 as _b64
import hashlib as _hashlib
import hmac as _hmac
import secrets as _secrets
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat, PrivateFormat
from cryptography.hazmat.primitives.asymmetric.utils import Prehashed, encode_dss_signature, decode_dss_signature


class EllipticCurve:
    def __eq__(self, o): return type(self) is type(o)
    def __hash__(self): return hash(self.name)


class SECP256K1(EllipticCurve):
    name, key_size = "secp256k1", 256
    _p = 2**256 - 2**32 - 977
    _a, _b = 0, 7
    _n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    _g = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798, 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
    _oid = bytes.fromhex("06052b8104000a")


class SECP256R1(EllipticCurve):
    name, key_size = "secp256r1", 256
    _p = 2**256 - 2**224 + 2**192 + 2**96 - 1
    _a, _b = _p - 3, 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
    _n = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
    _g = (0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296, 0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5)
    _oid = bytes.fromhex("06082a8648ce3d030107")


# Jacobian coordinates
def _dbl(c, P):
    X, Y, Z = P
    p = c._p
    if not Y or not Z:
        return 0, 1, 0
    YY = Y * Y % p
    S = 4 * X * YY % p
    M = 3 * X * X % p if c._a == 0 else (3 * X * X + c._a * pow(Z, 4, p)) % p
    X3 = (M * M - 2 * S) % p
    return X3, (M * (S - X3) - 8 * YY * YY) % p, 2 * Y * Z % p


def _add(c, P, Q):
    if not P[2]:
        return Q
    if not Q[2]:
        return P
    p = c._p
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    A, B = Z1 * Z1 % p, Z2 * Z2 % p
    U1, U2 = X1 * B % p, X2 * A % p
    S1, S2 = Y1 * Z2 * B % p, Y2 * Z1 * A % p
    if U1 == U2:
        return _dbl(c, P) if S1 == S2 else (0, 1, 0)
    H, R = U2 - U1, S2 - S1
    HH = H * H % p
    HHH, V = H * HH % p, U1 * HH % p
    X3 = (R * R - HHH - 2 * V) % p
    return X3, (R * (V - X3) - S1 * HHH) % p, H * Z1 * Z2 % p


def _mul(c, k, pt):
    P = (*pt, 1)
    R = (0, 1, 0)
    for b in bin(k)[2:]:
        R = _dbl(c, R)
        if b == "1":
            R = _add(c, R, P)
    return R


def _affine(c, P):
    if not P[2]:
        return None
    z = pow(P[2], -1, c._p)
    return P[0] * z * z % c._p, P[1] * z * z * z % c._p


def _on_curve(c, x, y):
    return 0 <= x < c._p and 0 <= y < c._p and (y * y - x * x * x - c._a * x - c._b) % c._p == 0


class ECDSA:
    def __init__(self, algorithm, deterministic_signing=False):
        self.algorithm = algorithm


class ECDH: pass


def _digest(data, alg):
    a = alg.algorithm
    if isinstance(a, Prehashed):
        if len(data) != a.digest_size:
            raise ValueError("The provided data must be the same length as the hash algorithm's digest size.")
        return bytes(data)
    return _hashlib.new(a.name.replace("-", "_"), data).digest()


class EllipticCurvePublicNumbers:
    def __init__(self, x, y, curve):
        self.x, self.y, self.curve = x, y, curve

    def public_key(self, backend=None):
        if not _on_curve(self.curve, self.x, self.y):
            raise ValueError("Invalid EC key. Point is not on the curve specified.")
        return EllipticCurvePublicKey(self.curve, (self.x, self.y))


class EllipticCurvePrivateNumbers:
    def __init__(self, private_value, public_numbers):
        self.private_value, self.public_numbers = private_value, public_numbers

    def private_key(self, backend=None):
        return derive_private_key(self.private_value, self.public_numbers.curve)


def _tlv(t, b):
    n = len(b)
    return bytes([t]) + (bytes([n]) if n < 128 else bytes([0x81, n]) if n < 256 else b"\x82" + n.to_bytes(2, "big")) + b


def _pem(name, der):
    s = _b64.b64encode(der).decode()
    return (f"-----BEGIN {name}-----\n" + "".join(s[i:i + 64] + "\n" for i in range(0, len(s), 64)) + f"-----END {name}-----\n").encode()


class EllipticCurvePublicKey:
    def __init__(self, curve, point):
        self.curve, self._pt = curve, point

    key_size = property(lambda s: s.curve.key_size)

    @classmethod
    def from_encoded_point(cls, curve, data):
        data = bytes(data)
        if not data:
            raise ValueError("data must not be an empty byte string")
        if data[0] not in (2, 3, 4):
            raise ValueError("Unsupported elliptic curve point type")
        if len(data) != (65 if data[0] == 4 else 33):
            raise ValueError("Invalid EC key.")
        p = curve._p
        x = int.from_bytes(data[1:33], "big")
        if data[0] == 4:
            y = int.from_bytes(data[33:], "big")
        else:
            v = (x * x * x + curve._a * x + curve._b) % p
            y = pow(v, (p + 1) // 4, p)
            if y & 1 != data[0] & 1:
                y = p - y
        if not _on_curve(curve, x, y):
            raise ValueError("Invalid EC key.")
        return cls(curve, (x, y))

    def public_numbers(self):
        return EllipticCurvePublicNumbers(*self._pt, self.curve)

    def public_bytes(self, encoding, format):
        x, y = (v.to_bytes(32, "big") for v in self._pt)
        if format is PublicFormat.CompressedPoint:
            return bytes([2 + (y[-1] & 1)]) + x
        full = b"\x04" + x + y
        if format is PublicFormat.UncompressedPoint:
            return full
        if format is PublicFormat.SubjectPublicKeyInfo:
            der = _tlv(0x30, _tlv(0x30, bytes.fromhex("06072a8648ce3d0201") + self.curve._oid) + _tlv(3, b"\0" + full))
            return der if encoding is Encoding.DER else _pem("PUBLIC KEY", der)
        raise ValueError("Unsupported format")

    def verify(self, signature, data, signature_algorithm):
        c = self.curve
        n = c._n
        e = int.from_bytes(_digest(data, signature_algorithm)[:32], "big")
        try:
            r, s = decode_dss_signature(bytes(signature))
        except ValueError:
            raise InvalidSignature from None
        if not (0 < r < n and 0 < s < n):
            raise InvalidSignature
        w = pow(s, -1, n)
        pt = _affine(c, _add(c, _mul(c, e * w % n, c._g), _mul(c, r * w % n, self._pt)))
        if pt is None or pt[0] % n != r:
            raise InvalidSignature

    def __eq__(self, o):
        return isinstance(o, EllipticCurvePublicKey) and self.curve == o.curve and self._pt == o._pt

    def __hash__(self):
        return hash(self._pt)


class EllipticCurvePrivateKey:
    def __init__(self, curve, d):
        self.curve, self._d = curve, d
        self._pub = None

    key_size = property(lambda s: s.curve.key_size)

    def public_key(self):
        if self._pub is None:
            self._pub = EllipticCurvePublicKey(self.curve, _affine(self.curve, _mul(self.curve, self._d, self.curve._g)))
        return self._pub

    def private_numbers(self):
        return EllipticCurvePrivateNumbers(self._d, self.public_key().public_numbers())

    def private_bytes(self, encoding, format, encryption_algorithm):
        d, pub = self._d.to_bytes(32, "big"), b"\x04" + b"".join(v.to_bytes(32, "big") for v in self.public_key()._pt)
        if format is PrivateFormat.TraditionalOpenSSL:
            der = _tlv(0x30, b"\x02\x01\x01" + _tlv(4, d) + _tlv(0xA0, self.curve._oid) + _tlv(0xA1, _tlv(3, b"\0" + pub)))
            return der if encoding is Encoding.DER else _pem("EC PRIVATE KEY", der)
        if format is PrivateFormat.PKCS8:
            k = _tlv(0x30, b"\x02\x01\x01" + _tlv(4, d) + _tlv(0xA1, _tlv(3, b"\0" + pub)))
            der = _tlv(0x30, b"\x02\x01\x00" + _tlv(0x30, bytes.fromhex("06072a8648ce3d0201") + self.curve._oid) + _tlv(4, k))
            return der if encoding is Encoding.DER else _pem("PRIVATE KEY", der)
        raise ValueError("Unsupported format")

    def exchange(self, algorithm, peer_public_key):
        return _affine(self.curve, _mul(self.curve, self._d, peer_public_key._pt))[0].to_bytes(32, "big")

    def sign(self, data, signature_algorithm):
        c = self.curve
        n = c._n
        h = _digest(data, signature_algorithm)[:32]
        e = int.from_bytes(h, "big")
        # nonce of RFC 6979, with SHA-256
        x = self._d.to_bytes(32, "big") + (e % n).to_bytes(32, "big")
        V, K = b"\1" * 32, b"\0" * 32
        for t in (b"\0", b"\1"):
            K = _hmac.digest(K, V + t + x, "sha256")
            V = _hmac.digest(K, V, "sha256")
        while True:
            V = _hmac.digest(K, V, "sha256")
            k = int.from_bytes(V, "big")
            if 0 < k < n:
                r = _affine(c, _mul(c, k, c._g))[0] % n
                s = pow(k, -1, n) * (e + r * self._d) % n
                if r and s:
                    return encode_dss_signature(r, s)
            K = _hmac.digest(K, V + b"\0", "sha256")
            V = _hmac.digest(K, V, "sha256")


def derive_private_key(private_value, curve, backend=None):
    if not isinstance(private_value, int):
        raise TypeError("private_value must be an integer type.")
    if private_value <= 0:
        raise ValueError("private_value must be a positive integer.")
    if private_value >= curve._n:
        raise ValueError("Invalid EC key.")
    return EllipticCurvePrivateKey(curve, int(private_value))


def generate_private_key(curve, backend=None):
    return EllipticCurvePrivateKey(curve, 1 + _secrets.randbelow(curve._n - 1))
