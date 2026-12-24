"""Key encodings."""
import enum
from cryptography.hazmat.primitives import _der


class Encoding(enum.Enum):
    PEM, DER, OpenSSH, Raw, X962, SMIME = "PEM", "DER", "OpenSSH", "Raw", "ANSI X9.62", "S/MIME"


class PublicFormat(enum.Enum):
    SubjectPublicKeyInfo, PKCS1, OpenSSH, Raw = "X.509 subjectPublicKeyInfo with PKCS#1", "Raw PKCS#1", "OpenSSH", "Raw"
    CompressedPoint, UncompressedPoint = "X9.62 Compressed Point", "X9.62 Uncompressed Point"


class PrivateFormat(enum.Enum):
    PKCS8, TraditionalOpenSSL, Raw, OpenSSH = "PKCS8", "TraditionalOpenSSL", "Raw", "OpenSSH"


class KeySerializationEncryption: pass
class NoEncryption(KeySerializationEncryption): pass


def _curve(der):
    from cryptography.hazmat.primitives.asymmetric import ec
    for c in (ec.SECP256R1, ec.SECP256K1):
        if der == c._oid:
            return c()
    raise ValueError(f"LeanPython does not support the curve {_der.oid_text(_der.read(der)[1])}")


def _point(bits, curve):
    from cryptography.hazmat.primitives.asymmetric import ec
    return ec.EllipticCurvePublicKey.from_encoded_point(curve, bits[1:])


def _algorithm(body):
    """Curve named by the AlgorithmIdentifier of an EC key."""
    (_, oid, _), *params = _der.items(body)
    if _der.oid_text(oid) != "1.2.840.10045.2.1":
        raise ValueError(f"LeanPython supports elliptic curve keys only, not {_der.oid_text(oid)}")
    return _curve(params[0][2])


def _ec_private(body, curve):
    from cryptography.hazmat.primitives.asymmetric import ec
    parts = _der.items(body)
    for tag, v, _ in parts[2:]:
        if tag == 0xA0:
            curve = _curve(v)
    return ec.derive_private_key(int.from_bytes(parts[1][1], "big"), curve)


def _body(data):
    """What is in the only element of `data`, a sequence."""
    tag, body, end = _der.read(bytes(data))
    if tag != 0x30 or end != len(data):
        raise ValueError("Could not deserialize key data. The data may be in an incorrect format, or it may be encrypted with an unsupported algorithm.")
    return body


def load_der_public_key(data, backend=None):
    parts = _der.items(_body(data))
    if [p[0] for p in parts] != [0x30, 3]:
        raise ValueError("Could not deserialize key data: this is not a public key.")
    return _point(parts[1][1], _algorithm(parts[0][1]))


def load_pem_public_key(data, backend=None):
    name, der = _der.unpem(data)
    if name != "PUBLIC KEY":
        raise ValueError(f"Valid PEM but no BEGIN PUBLIC KEY/END PUBLIC KEY delimiters. Are you sure this is a public key? ({name})")
    return load_der_public_key(der)


def load_der_private_key(data, password=None, backend=None):
    if password is not None:
        raise TypeError("Password was given but private key is not encrypted.")
    parts = _der.items(_body(data))
    kinds = [p[0] for p in parts]
    if kinds[:2] == [2, 4]:
        return _ec_private(_body(data), None)
    if kinds[:3] != [2, 0x30, 4]:
        raise ValueError("Could not deserialize key data: this is not a private key.")
    return _ec_private(_body(parts[2][1]), _algorithm(parts[1][1]))


def load_pem_private_key(data, password=None, backend=None):
    name, der = _der.unpem(data)
    if name == "ENCRYPTED PRIVATE KEY":
        raise NotImplementedError("encrypted private keys are not available in LeanPython")
    if name not in ("PRIVATE KEY", "EC PRIVATE KEY"):
        raise ValueError("Valid PEM but no BEGIN/END delimiters for a private key found. Are you sure this is a private key?")
    return load_der_private_key(der, password)
