# int(text, base): every base, texts around 64 bits, characters next to the digits
import random

r = random.Random(1)
D = "0123456789abcdefghijklmnopqrstuvwxyz"


def text(n, base):
    out = ""
    while n:
        n, d = divmod(n, base)
        out = D[d] + out
    return out or "0"


def read(s, base):
    try:
        return int(s, base)
    except ValueError as e:
        return f"{e}"


class S(str):
    pass


for base in range(2, 37):
    for n in [0, 1, base - 1, base, 2**31, 2**62, 2**63 - 1, 2**63, 2**64 - 1, 2**64, 2**65 + 3] + [r.getrandbits(r.randrange(1, 90)) for _ in range(40)]:
        t = text(n, base)
        for s in t, t.upper(), "000" + t, S(t), t.encode(), t.upper().encode(), bytearray(t.encode()):
            assert int(s, base) == n, (s, base)
        for s in "-" + t, " " + t + "\n", "+" + t, b"-" + t.encode():
            assert abs(int(s, base)) == n, (s, base)
    # the character after the last digit, and those between the digits and the letters
    print(base, read(D[base] if base < 36 else "{", base), read("1" + D[base].upper() if base < 36 else "1[", base))
for base in 2, 10, 16, 36:
    for c in range(256):
        s = bytes([c])
        got = read(s, base)
        if isinstance(got, int):
            assert got == D.index(chr(c).lower()) < base, (c, base)
        else:
            assert c >= 128 or chr(c).lower() not in D[:base], (c, base)
            print(got, end="; " if c % 8 else "\n")
        try:
            assert (int("1" + chr(c) + "1", base) == int("1" + chr(c) + "1", base)) and (c == 95 or chr(c).lower() in D[:base])
        except ValueError:
            assert c != 95 and chr(c).lower() not in D[:base], (c, base)
    print()
for s in "", b"", " ", "_1", "1_", "1__1", "1_1", "0x1f", "0X1F", "1f", "٣٤", "1 1", "1\0", b"1\0", "\u0661f", "-", "+-1", "1" * 63, "1" * 64, "2" * 63:
    print([read(s, base) for base in (0, 2, 8, 10, 16, 36)])
for base in -1, 1, 37:
    print(read("1", base))
for s in 5, None, 1.5, memoryview(b"11"):
    try:
        print(int(s, 2))
    except TypeError as e:
        print(e)
