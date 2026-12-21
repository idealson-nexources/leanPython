"""Constants and types of `ssl`; TLS itself is not available."""
import enum
from _unsupported import unavailable, unavailable_class


class SSLError(OSError): pass
class SSLCertVerificationError(SSLError, ValueError): pass


class VerifyMode(enum.IntEnum):
    CERT_NONE, CERT_OPTIONAL, CERT_REQUIRED = 0, 1, 2


CERT_NONE, CERT_OPTIONAL, CERT_REQUIRED = VerifyMode
SSLContext, SSLSocket, SSLObject = (unavailable_class("ssl." + n) for n in ("SSLContext", "SSLSocket", "SSLObject"))
create_default_context = unavailable("ssl.create_default_context")
PROTOCOL_TLS_CLIENT, PROTOCOL_TLS_SERVER = 16, 17
