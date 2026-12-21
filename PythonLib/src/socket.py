"""Address helpers and constants of `socket`; there is no network access."""
import enum
from _unsupported import unavailable, unavailable_class

error = OSError
timeout = TimeoutError
class gaierror(OSError): pass
class herror(OSError): pass


class AddressFamily(enum.IntEnum):
    AF_UNIX, AF_INET, AF_INET6 = 1, 2, 10


class SocketKind(enum.IntEnum):
    SOCK_STREAM, SOCK_DGRAM = 1, 2


AF_UNIX, AF_INET, AF_INET6 = AddressFamily
SOCK_STREAM, SOCK_DGRAM = SocketKind
SOL_SOCKET, SO_REUSEADDR, SO_BROADCAST, IPPROTO_TCP, IPPROTO_UDP, TCP_NODELAY = 1, 2, 6, 6, 17, 1
socket = unavailable_class("socket.socket")
create_connection = unavailable("socket.create_connection")
getaddrinfo = unavailable("socket.getaddrinfo")
def gethostname(): return "localhost"


def inet_aton(s):
    import ipaddress
    try:
        return ipaddress.IPv4Address(s).packed
    except ValueError:
        raise OSError("illegal IP address string passed to inet_aton") from None


def inet_ntoa(b):
    import ipaddress
    return str(ipaddress.IPv4Address(bytes(b)))


def inet_pton(af, s):
    import ipaddress
    try:
        return (ipaddress.IPv4Address if af == 2 else ipaddress.IPv6Address)(s).packed
    except ValueError:
        raise OSError("illegal IP address string passed to inet_pton") from None


def inet_ntop(af, b):
    import ipaddress
    return str((ipaddress.IPv4Address if af == 2 else ipaddress.IPv6Address)(bytes(b)))


def htons(x): return int.from_bytes(x.to_bytes(2, "little"), "big")
def htonl(x): return int.from_bytes(x.to_bytes(4, "little"), "big")
ntohs, ntohl = htons, htonl
