"""DER form of ECDSA signatures."""


class Prehashed:
    def __init__(self, algorithm):
        self._algorithm, self.digest_size = algorithm, algorithm.digest_size


def _int(x):
    if not isinstance(x, int):
        raise TypeError(f"'{type(x).__name__}' object is not an instance of 'int'")
    if x < 0:
        raise ValueError("Negative integers are not supported")
    b = x.to_bytes(x.bit_length() // 8 + 1, "big")
    return b"\x02" + bytes([len(b)]) + b


def encode_dss_signature(r, s):
    b = _int(r) + _int(s)
    return b"\x30" + (bytes([len(b)]) if len(b) < 128 else b"\x81" + bytes([len(b)])) + b


def decode_dss_signature(sig):
    try:
        i = 2 if sig[1] < 128 else 3
        if i == 3 and (sig[1] != 0x81 or sig[2] < 128):
            raise ValueError
        if sig[0] != 0x30 or len(sig) != i + sig[i - 1]:
            raise ValueError
        out = []
        for _ in range(2):
            n = sig[i + 1]
            b = sig[i + 2:i + 2 + n]
            if sig[i] != 2 or len(b) != n or not n or b[0] >= 128 or n > 1 and b[0] == 0 and b[1] < 128:
                raise ValueError
            out.append(int.from_bytes(b, "big"))
            i += 2 + n
        if i != len(sig):
            raise ValueError
    except (IndexError, ValueError):
        raise ValueError("error parsing asn1 value") from None
    return tuple(out)
