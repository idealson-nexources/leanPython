"""X.509 names; certificates cannot be built or parsed."""
import secrets as _secrets
from _unsupported import unavailable, unavailable_class


class ObjectIdentifier:
    def __init__(self, dotted_string): self.dotted_string = dotted_string
    def __eq__(self, o): return isinstance(o, ObjectIdentifier) and self.dotted_string == o.dotted_string
    def __hash__(self): return hash(self.dotted_string)
    def __repr__(self): return f"<ObjectIdentifier(oid={self.dotted_string}, name=Unknown OID)>"


Certificate, CertificateBuilder, Name, SubjectKeyIdentifier, UnrecognizedExtension = (
    unavailable_class("cryptography.x509." + n) for n in ("Certificate", "CertificateBuilder", "Name", "SubjectKeyIdentifier", "UnrecognizedExtension"))
load_der_x509_certificate = unavailable("cryptography.x509.load_der_x509_certificate")
load_pem_x509_certificate = unavailable("cryptography.x509.load_pem_x509_certificate")
def random_serial_number(): return _secrets.randbits(159)
