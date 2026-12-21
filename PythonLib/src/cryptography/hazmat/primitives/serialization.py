"""Key encodings."""
import enum


class Encoding(enum.Enum):
    PEM, DER, OpenSSH, Raw, X962, SMIME = "PEM", "DER", "OpenSSH", "Raw", "ANSI X9.62", "S/MIME"


class PublicFormat(enum.Enum):
    SubjectPublicKeyInfo, PKCS1, OpenSSH, Raw = "X.509 subjectPublicKeyInfo with PKCS#1", "Raw PKCS#1", "OpenSSH", "Raw"
    CompressedPoint, UncompressedPoint = "X9.62 Compressed Point", "X9.62 Uncompressed Point"


class PrivateFormat(enum.Enum):
    PKCS8, TraditionalOpenSSL, Raw, OpenSSH = "PKCS8", "TraditionalOpenSSL", "Raw", "OpenSSH"


class KeySerializationEncryption: pass
class NoEncryption(KeySerializationEncryption): pass
