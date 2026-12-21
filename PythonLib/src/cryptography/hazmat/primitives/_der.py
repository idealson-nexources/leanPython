"""Distinguished Encoding Rules: the few ASN.1 types keys and certificates need."""
import base64


def tlv(tag, body):
    n = len(body)
    size = bytes([n]) if n < 128 else bytes([128 + (n.bit_length() + 7) // 8]) + n.to_bytes((n.bit_length() + 7) // 8, "big")
    return bytes([tag]) + size + body


def integer(n): return tlv(2, n.to_bytes(n.bit_length() // 8 + 1, "big", signed=True))


def oid(dotted):
    a, b, *rest = map(int, dotted.split("."))
    out = bytearray()
    for n in [a * 40 + b, *rest]:
        part = [n & 127]
        while n := n >> 7:
            part.append(128 | n & 127)
        out += bytes(reversed(part))
    return tlv(6, bytes(out))


def oid_text(body):
    ns, n = [], 0
    for b in body:
        n = n << 7 | b & 127
        if b < 128:
            ns.append(n)
            n = 0
    a = min(ns[0] // 40, 2)
    return ".".join(map(str, [a, ns[0] - 40 * a, *ns[1:]]))


def read(data, i=0):
    """(tag, contents, offset after the element) of the element at `i`."""
    if i + 2 > len(data):
        raise ValueError("error parsing asn1 value: ShortData")
    tag, n = data[i], data[i + 1]
    i += 2
    if n >= 128:
        k = n - 128
        if not 0 < k <= 4 or i + k > len(data):
            raise ValueError("error parsing asn1 value: InvalidLength")
        n = int.from_bytes(data[i:i + k], "big")
        i += k
    if i + n > len(data):
        raise ValueError("error parsing asn1 value: ShortData")
    return tag, data[i:i + n], i + n


def items(body):
    out, i = [], 0
    while i < len(body):
        start = i
        tag, v, i = read(body, i)
        out.append((tag, v, body[start:i]))
    return out


def pem(name, der):
    t = base64.b64encode(der).decode()
    return f"-----BEGIN {name}-----\n{''.join(t[i:i + 64] + chr(10) for i in range(0, len(t), 64))}-----END {name}-----\n".encode()


def unpem(data):
    """(label, DER bytes) of the first PEM block."""
    lines = bytes(data).decode("ascii", "replace").splitlines()
    for i, line in enumerate(lines):
        if line.startswith("-----BEGIN ") and line.rstrip().endswith("-----"):
            name = line.strip()[11:-5]
            end = f"-----END {name}-----"
            for j in range(i + 1, len(lines)):
                if lines[j].strip() == end:
                    return name, base64.b64decode("".join(lines[i + 1:j]))
    raise ValueError("Unable to load PEM file. See https://cryptography.io/en/latest/faq/#why-can-t-i-import-my-pem-file for more details. MalformedFraming")
