from cryptography.x509 import NameOID, ObjectIdentifier


class ExtensionOID:
    SUBJECT_KEY_IDENTIFIER = ObjectIdentifier("2.5.29.14")
    BASIC_CONSTRAINTS = ObjectIdentifier("2.5.29.19")


class SignatureAlgorithmOID:
    ECDSA_WITH_SHA256 = ObjectIdentifier("1.2.840.10045.4.3.2")
