"""X.509 certificates signed with ECDSA: building, encoding, parsing and signature checks."""
import datetime as _dt
import enum as _enum
import os as _os
from cryptography.hazmat.primitives import _der, hashes, serialization
from cryptography.hazmat.primitives.asymmetric import ec

_ECDSA_SHA256 = "1.2.840.10045.4.3.2"
_NAMES = {"2.5.4.3": "commonName", "2.5.4.6": "countryName", "2.5.4.7": "localityName", "2.5.4.8": "stateOrProvinceName",
          "2.5.4.10": "organizationName", "2.5.4.11": "organizationalUnitName", "2.5.29.14": "subjectKeyIdentifier",
          "2.5.29.19": "basicConstraints", _ECDSA_SHA256: "ecdsa-with-SHA256"}
_SHORT = {"2.5.4.3": "CN", "2.5.4.6": "C", "2.5.4.7": "L", "2.5.4.8": "ST", "2.5.4.10": "O", "2.5.4.11": "OU"}


class ExtensionNotFound(Exception):
    def __init__(self, msg, oid):
        super().__init__(msg)
        self.oid = oid


class DuplicateExtension(ExtensionNotFound): pass


class Version(_enum.Enum):
    v1 = 0
    v3 = 2


class ObjectIdentifier:
    def __init__(self, dotted_string):
        p = dotted_string.split(".")
        if len(p) < 2 or not all(x.isdigit() for x in p) or int(p[0]) > 2 or int(p[0]) < 2 and int(p[1]) > 39:
            raise ValueError(f"Invalid object identifier: {dotted_string}")
        self.dotted_string = dotted_string

    @property
    def _name(self): return _NAMES.get(self.dotted_string, "Unknown OID")
    def __eq__(self, o): return self.dotted_string == o.dotted_string if isinstance(o, ObjectIdentifier) else NotImplemented
    def __hash__(self): return hash(self.dotted_string)
    def __repr__(self): return f"<ObjectIdentifier(oid={self.dotted_string}, name={self._name})>"


class NameOID:
    COMMON_NAME = ObjectIdentifier("2.5.4.3")
    COUNTRY_NAME = ObjectIdentifier("2.5.4.6")
    LOCALITY_NAME = ObjectIdentifier("2.5.4.7")
    STATE_OR_PROVINCE_NAME = ObjectIdentifier("2.5.4.8")
    ORGANIZATION_NAME = ObjectIdentifier("2.5.4.10")
    ORGANIZATIONAL_UNIT_NAME = ObjectIdentifier("2.5.4.11")


class NameAttribute:
    def __init__(self, oid, value):
        if not isinstance(oid, ObjectIdentifier):
            raise TypeError("oid argument must be an ObjectIdentifier instance.")
        if not isinstance(value, str):
            raise TypeError("value argument must be a str")
        if oid.dotted_string not in _SHORT:
            raise NotImplementedError(f"LeanPython does not know the type of the attribute {oid.dotted_string} of a name")
        if low := {"2.5.4.6": 2, "2.5.4.3": 1}.get(oid.dotted_string):
            n, high = len(value.encode()), 2 if low == 2 else 64
            if not low <= n <= high:
                raise ValueError(f"Attribute's length must be >= {low} and <= {high}, but it was {n}")
        self.oid, self.value = oid, value

    def _encode(self):
        tag = 19 if self.oid == NameOID.COUNTRY_NAME else 12
        return _der.tlv(0x31, _der.tlv(0x30, _der.oid(self.oid.dotted_string) + _der.tlv(tag, self.value.encode())))

    def rfc4514_string(self):
        v = "".join(["\\" + c if c in '\\"+,;<>' else "\\00" if c == "\0" else c for c in self.value])
        if v[:1] == "#" or v[:1] == " " and len(v) > 1:
            v = "\\" + v
        if v[-1:] == " ":
            v = v[:-1] + "\\ "
        return f"{_SHORT[self.oid.dotted_string]}={v}"

    def __eq__(self, o): return (self.oid, self.value) == (o.oid, o.value) if isinstance(o, NameAttribute) else NotImplemented
    def __hash__(self): return hash((self.oid, self.value))
    def __repr__(self): return f"<NameAttribute(oid={self.oid}, value={self.value!r})>"


class Name:
    def __init__(self, attributes):
        self._attributes = list(attributes)
        if not all(isinstance(a, NameAttribute) for a in self._attributes):
            raise TypeError("attributes must be a list of NameAttribute or a list RelativeDistinguishedName")

    def _encode(self): return _der.tlv(0x30, b"".join(a._encode() for a in self._attributes))

    @classmethod
    def _decode(cls, body):
        out = []
        for _, rdn, _ in _der.items(body):
            for _, attr, _ in _der.items(rdn):
                (_, o, _), (_, v, _) = _der.items(attr)
                out.append(NameAttribute(ObjectIdentifier(_der.oid_text(o)), v.decode()))
        return cls(out)

    def public_bytes(self, backend=None): return self._encode()
    def get_attributes_for_oid(self, oid): return [a for a in self._attributes if a.oid == oid]
    def rfc4514_string(self): return ",".join(a.rfc4514_string() for a in reversed(self._attributes))
    def __iter__(self): return iter(self._attributes)
    def __len__(self): return len(self._attributes)
    def __eq__(self, o): return self._attributes == o._attributes if isinstance(o, Name) else NotImplemented
    def __hash__(self): return hash(tuple(self._attributes))
    def __repr__(self): return f"<Name({self.rfc4514_string()})>"


class ExtensionType:
    oid = None

    def _state(self): return self.public_bytes()
    def __eq__(self, o): return self._state() == o._state() if type(o) is type(self) else NotImplemented
    def __hash__(self): return hash(self._state())


class SubjectKeyIdentifier(ExtensionType):
    oid = ObjectIdentifier("2.5.29.14")

    def __init__(self, digest): self.digest = digest

    @classmethod
    def from_public_key(cls, key):
        import hashlib
        return cls(hashlib.sha1(key.public_bytes(serialization.Encoding.X962, serialization.PublicFormat.UncompressedPoint)).digest())

    @property
    def key_identifier(self): return self.digest
    def public_bytes(self): return _der.tlv(4, self.digest)
    def __repr__(self): return f"<SubjectKeyIdentifier(digest={self.digest!r})>"


class BasicConstraints(ExtensionType):
    oid = ObjectIdentifier("2.5.29.19")

    def __init__(self, ca, path_length):
        if not isinstance(ca, bool):
            raise TypeError("ca must be a boolean value")
        if path_length is not None and not ca:
            raise ValueError("path_length must be None when ca is False")
        if path_length is not None and (not isinstance(path_length, int) or path_length < 0):
            raise TypeError("path_length must be a non-negative integer or None")
        self.ca, self.path_length = ca, path_length

    def public_bytes(self):
        return _der.tlv(0x30, (_der.tlv(1, b"\xff") if self.ca else b"") + (b"" if self.path_length is None else _der.integer(self.path_length)))

    def __repr__(self): return f"<BasicConstraints(ca={self.ca}, path_length={self.path_length})>"


class UnrecognizedExtension(ExtensionType):
    def __init__(self, oid, value):
        if not isinstance(oid, ObjectIdentifier):
            raise TypeError("oid must be an ObjectIdentifier")
        self.oid, self.value = oid, value

    def _state(self): return (self.oid, self.value)
    def public_bytes(self): return self.value
    def __repr__(self): return f"<UnrecognizedExtension(oid={self.oid}, value={self.value!r})>"


class Extension:
    def __init__(self, oid, critical, value): self.oid, self.critical, self.value = oid, critical, value

    def __eq__(self, o):
        return (self.oid, self.critical, self.value) == (o.oid, o.critical, o.value) if isinstance(o, Extension) else NotImplemented

    def __hash__(self): return hash((self.oid, self.critical, self.value))
    def __repr__(self): return f"<Extension(oid={self.oid}, critical={self.critical}, value={self.value})>"


class Extensions:
    def __init__(self, extensions): self._extensions = list(extensions)

    def get_extension_for_oid(self, oid):
        for e in self:
            if e.oid == oid:
                return e
        raise ExtensionNotFound(f"No {oid} extension was found", oid)

    def get_extension_for_class(self, extclass):
        if extclass is UnrecognizedExtension:
            raise TypeError("UnrecognizedExtension can't be used with get_extension_for_class because more than one instance of the class may be present.")
        for e in self:
            if isinstance(e.value, extclass):
                return e
        raise ExtensionNotFound(f"No {extclass} extension was found", extclass.oid)

    def __iter__(self): return iter(self._extensions)
    def __len__(self): return len(self._extensions)
    def __getitem__(self, i): return self._extensions[i]
    def __repr__(self): return f"<Extensions({self._extensions})>"


def _extension(oid, body):
    if oid == SubjectKeyIdentifier.oid:
        return SubjectKeyIdentifier(_der.read(body)[1])
    if oid == BasicConstraints.oid:
        ca, n = False, None
        for t, v, _ in _der.items(_der.read(body)[1]):
            if t == 1:
                ca = v != b"\0"
            else:
                n = int.from_bytes(v, "big")
        return BasicConstraints(ca, n)
    return UnrecognizedExtension(oid, body)


def _utc(t):
    if not isinstance(t, _dt.datetime):
        raise TypeError("Expecting datetime object.")
    if t.tzinfo is not None:
        t = t.astimezone(_dt.timezone.utc).replace(tzinfo=None)
    return t.replace(microsecond=0)


def _time(t):
    s = f"{t.year:04}{t.month:02}{t.day:02}{t.hour:02}{t.minute:02}{t.second:02}Z"
    return _der.tlv(23, s[2:].encode()) if t.year < 2050 else _der.tlv(24, s.encode())


def _untime(tag, v):
    s = v.decode()
    if tag == 23:
        s = ("19" if int(s[:2]) >= 50 else "20") + s
    return _dt.datetime(int(s[:4]), int(s[4:6]), int(s[6:8]), int(s[8:10]), int(s[10:12]), int(s[12:14]))


class Certificate:
    def __init__(self, der):
        self._der = der = bytes(der)
        tag, body, end = _der.read(der)
        if tag != 0x30 or end != len(der):
            raise ValueError("error parsing asn1 value: ParseError { kind: UnexpectedTag }")
        (_, tbs, self.tbs_certificate_bytes), (_, alg, _), (_, sig, _) = _der.items(body)
        self.signature = sig[1:]
        self.signature_algorithm_oid = ObjectIdentifier(_der.oid_text(_der.items(alg)[0][1]))
        f = _der.items(tbs)
        self.version = Version.v1
        if f[0][0] == 0xA0:
            self.version = Version(_der.items(f.pop(0)[1])[0][1][-1])
        self.serial_number = int.from_bytes(f[0][1], "big")
        self.issuer, self.subject = Name._decode(f[2][1]), Name._decode(f[4][1])
        self.not_valid_before, self.not_valid_after = (_untime(t, v) for t, v, _ in _der.items(f[3][1]))
        self._spki = f[5][2]
        exts = []
        for t, v, _ in f[6:]:
            if t == 0xA3:
                for _, e, _ in _der.items(_der.read(v)[1]):
                    parts = _der.items(e)
                    oid = ObjectIdentifier(_der.oid_text(parts[0][1]))
                    exts.append(Extension(oid, len(parts) == 3 and parts[1][1] != b"\0", _extension(oid, parts[-1][1])))
        self.extensions = Extensions(exts)

    @property
    def not_valid_before_utc(self): return self.not_valid_before.replace(tzinfo=_dt.timezone.utc)
    @property
    def not_valid_after_utc(self): return self.not_valid_after.replace(tzinfo=_dt.timezone.utc)
    @property
    def signature_hash_algorithm(self):
        if self.signature_algorithm_oid.dotted_string != _ECDSA_SHA256:
            raise NotImplementedError(f"signature algorithm {self.signature_algorithm_oid} is not available in LeanPython")
        return hashes.SHA256()

    def public_key(self): return serialization.load_der_public_key(self._spki)

    def public_bytes(self, encoding):
        if encoding is serialization.Encoding.DER:
            return self._der
        if encoding is serialization.Encoding.PEM:
            return _der.pem("CERTIFICATE", self._der)
        raise TypeError("encoding must be Encoding.DER or Encoding.PEM")

    def fingerprint(self, algorithm):
        h = hashes.Hash(algorithm)
        h.update(self._der)
        return h.finalize()

    def verify_directly_issued_by(self, issuer):
        if self.issuer != issuer.subject:
            raise ValueError("Issuer certificate subject does not match certificate issuer")
        issuer.public_key().verify(self.signature, self.tbs_certificate_bytes, ec.ECDSA(self.signature_hash_algorithm))

    def __eq__(self, o): return self._der == o._der if isinstance(o, Certificate) else NotImplemented
    def __hash__(self): return hash(self._der)
    def __repr__(self): return f"<Certificate(subject={self.subject}, ...)>"


def load_der_x509_certificate(data, backend=None): return Certificate(data)


def load_pem_x509_certificate(data, backend=None):
    name, der = _der.unpem(data)
    if name not in ("CERTIFICATE", "X509 CERTIFICATE"):
        raise ValueError("Valid PEM but no BEGIN CERTIFICATE/END CERTIFICATE delimiters. Are you sure this is a certificate?")
    return Certificate(der)


def random_serial_number(): return int.from_bytes(_os.urandom(20), "big") >> 1


class CertificateBuilder:
    def __init__(self): self._f, self._exts = {}, []

    def _with(self, label, key, v):
        if key in self._f:
            raise ValueError(f"The {label} may only be set once.")
        b = CertificateBuilder()
        b._f, b._exts = {**self._f, key: v}, self._exts
        return b

    def _name(self, label, key, v):
        if not isinstance(v, Name):
            raise TypeError("Expecting x509.Name object.")
        return self._with(label, key, v)

    def subject_name(self, name): return self._name("subject name", "subject", name)
    def issuer_name(self, name): return self._name("issuer name", "issuer", name)
    def public_key(self, key): return self._with("public key", "key", key)

    def serial_number(self, number):
        if not isinstance(number, int):
            raise TypeError("Serial number must be of integral type.")
        if number <= 0:
            raise ValueError("The serial number should be positive.")
        if number.bit_length() >= 160:
            raise ValueError("The serial number should not be more than 159 bits.")
        return self._with("serial number", "serial", number)

    def not_valid_before(self, time):
        time = _utc(time)
        if time < _dt.datetime(1950, 1, 1):
            raise ValueError("The not valid before date must be on or after 1950 January 1).")
        if "after" in self._f and time > self._f["after"]:
            raise ValueError("The not valid before date must be before the not valid after date.")
        return self._with("not valid before", "before", time)

    def not_valid_after(self, time):
        time = _utc(time)
        if time < _dt.datetime(1950, 1, 1):
            raise ValueError("The not valid after date must be on or after 1950 January 1.")
        if "before" in self._f and time < self._f["before"]:
            raise ValueError("The not valid after date must be after the not valid before date.")
        return self._with("not valid after", "after", time)

    def add_extension(self, extval, critical):
        if not isinstance(extval, ExtensionType):
            raise TypeError("extension must be an ExtensionType")
        if any(e.oid == extval.oid for e in self._exts):
            raise ValueError("This extension has already been set.")
        b = CertificateBuilder()
        b._f, b._exts = self._f, [*self._exts, Extension(extval.oid, critical, extval)]
        return b

    def sign(self, private_key, algorithm, backend=None):
        for k, label in (("subject", "a subject name"), ("issuer", "an issuer name"), ("serial", "a serial number"),
                         ("before", "a not valid before time"), ("after", "a not valid after time"), ("key", "a public key")):
            if k not in self._f:
                raise ValueError(f"A certificate must have {label}")
        if not isinstance(private_key, ec.EllipticCurvePrivateKey) or not isinstance(algorithm, hashes.SHA256):
            raise NotImplementedError("LeanPython signs certificates with ECDSA and SHA-256 only")
        f = self._f
        alg = _der.tlv(0x30, _der.oid(_ECDSA_SHA256))
        exts = b"".join(_der.tlv(0x30, _der.oid(e.oid.dotted_string) + (_der.tlv(1, b"\xff") if e.critical else b"") + _der.tlv(4, e.value.public_bytes()))
                        for e in self._exts)
        tbs = _der.tlv(0x30, _der.tlv(0xA0, _der.integer(2)) + _der.integer(f["serial"]) + alg + f["issuer"]._encode()
                       + _der.tlv(0x30, _time(f["before"]) + _time(f["after"])) + f["subject"]._encode()
                       + f["key"].public_bytes(serialization.Encoding.DER, serialization.PublicFormat.SubjectPublicKeyInfo)
                       + (_der.tlv(0xA3, _der.tlv(0x30, exts)) if exts else b""))
        return Certificate(_der.tlv(0x30, tbs + alg + _der.tlv(3, b"\0" + private_key.sign(tbs, ec.ECDSA(algorithm)))))
