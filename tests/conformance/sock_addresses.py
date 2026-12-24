# addresses of the families that Linux has beside Internet and Unix: what is refused, and how. The sockets are of another family, so nothing is sent.
from socket import *

a, b = socketpair()


def of(family, proto=0):
    return socket(family, SOCK_RAW, proto, fileno=a.fileno())


def attempt(s, f, *args, **kw):
    try:
        print(s.family.name if s.family != 42 else 42, s.proto, f, args, kw, "->", getattr(s, f)(*args, **kw))
    except Exception as e:
        print(int(s.family), s.proto, f, args, kw, type(e).__name__, "errno" if getattr(e, "errno", None) else e)
    return s


for args in ("lo", (), ("lo",), (1, 2), ("lo", "x"), ("lo", 1 << 40), ("no-such", 3), ("lo", 70000), ("lo", 3, 0, 1, b"123456789"), ("lo", 3, 0, 1, "x"), ("l\0o", 3)):
    attempt(of(AF_PACKET), "bind", args).detach()
for proto in CAN_RAW, CAN_BCM, CAN_ISOTP, CAN_J1939, 0:
    for args in ("lo", (), (1,), ("no-such",), ("x" * 16,), ("a\0",), ("lo", "x", 3), ("lo", 1, 2), ("no-such", 1, 2), ("lo", 1, 2, "x"), ("no-such", 1, 2, 3), (b"no-such", 1, 2, 3)):
        attempt(of(AF_CAN, proto), "connect", args).detach()
for args in ("x", (), (1, 2, 3), (9, 1, 2, 3), (1, 2, 3, "x"), (1, 2, 3, 4, 5, 6), (1, 2, 3, 4), (2, 2, 3, 4, 1), (3, 2, 3, 4, 1)):
    attempt(of(AF_TIPC), "sendto", b"data", args).detach()
for args in ("x", (), ("hash",), ("hash", 3), ("x" * 14, "sha1"), ("hash", "x" * 64), ("hash", "a\0"), ("hash", "sha1", "x"), ("hash", "sha1", 1, 2, 3), ("hash", "sha1", 1, 2)):
    attempt(of(AF_ALG), "bind", args).detach()
for family in 42, AF_VSOCK:
    for args in ("x", (1,), (1, "x"), (1, 2, 3)):
        attempt(of(family), "bind", args).detach()
for args in ("x", (1,), ("127.0.0.1", 70000)):
    attempt(of(AF_RDS), "bind", args).detach()

attempt(a, "sendmsg_afalg", [b"x"], op=1)
s = of(AF_ALG)
for kw in {}, {"op": "x"}, {"op": -1}, {"op": 1 << 40}, {"op": 1, "iv": "x"}, {"op": 1, "assoclen": -1}, {"op": 1, "assoclen": 1 << 40}, {"op": 1, "assoclen": "x"}:
    attempt(s, "sendmsg_afalg", **kw)
attempt(s, "sendmsg_afalg", 5, op=1)
attempt(s, "sendmsg_afalg", ["x"], op=1)
# control messages of another level are passed over by a Unix socket
attempt(s, "sendmsg_afalg", [b"some ", b"data"], op=ALG_OP_ENCRYPT, iv=b"0123456789abcdef", assoclen=7)
print(b.recv(100))
attempt(s, "sendmsg", [b"more ", b"data"], [(SOL_ALG, ALG_SET_OP, b"\1\0\0\0")])
print(b.recv(100))
for data, control in (5, []), ([b"x"], 5), ([b"x"], [5]), ([b"x"], [(1, 2)]), ([b"x"], [("x", 2, b"")]), ([b"x"], [(1, 2, "x")]):
    attempt(s, "sendmsg", data, control)
s.detach()
