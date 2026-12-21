print(7 // 2, -7 // 2, 7 % -3, -7 % 3, 7.5 // 2, -7.5 % 2, divmod(-7, 2), divmod(7.5, 2))
print(2 ** 100, 2 ** -1, 0 ** 0, pow(3, 100, 7), pow(3, -1, 7), 10 ** 20 // 3, -(2 ** 70) >> 3, 1 << 70)
print(5 & 3, 5 | 3, 5 ^ 3, ~5, -5 & 0xFF, -5 >> 1, True + True, True & False, 1 == 1.0, hash(1) == hash(1.0))
print(round(2.5), round(3.5), round(-2.5), round(2.675, 2), round(1234, -2), round(1.5), type(round(1.0)))
print(int("ff", 16), int("0b101", 0), int(" 42 "), int(3.9), int(-3.9), int("1_000"), float("1.5"), float(" 2 "), int("-10", 2))
print(abs(-5), abs(-5.5), min(3, 1, 2), max([1, 5, 3]), min("abc", key=ord), max([], default=0), sum([0.1] * 3), sum([1, 2], 10))
print((255).to_bytes(2, "big"), int.from_bytes(b"\x01\x00", "little"), (10).bit_length(), (-1).to_bytes(1, "big", signed=True), (7).bit_count())
print(1 / 3, 10 / 2, 1e3, 3 / 2 * 2, 1.0 == 1, 0.1 + 0.2 == 0.3, 3.0.is_integer(), (0.5).as_integer_ratio())
print(hex(255), oct(8), bin(5), hex(-255), 0x_ff, 0o17, 0b11, 1_000_000, 1 < 2 < 3, 1 < 2 > 3)
import math
print(math.pi, math.sqrt(2), math.floor(-1.5), math.ceil(1.2), math.gcd(12, 18), math.factorial(20), math.isqrt(99), math.log(math.e), math.log2(8), math.hypot(3, 4), math.comb(5, 2), math.inf, math.lcm(4, 6), math.prod([1, 2, 3]), math.trunc(2.7), math.isclose(0.1 + 0.2, 0.3), math.cos(0), math.atan2(1, 1), math.fsum([0.1] * 10), math.degrees(math.pi), math.copysign(1, -0.0), math.exp(1), math.perm(5, 2))
c = 1 + 2j; print(c * c, abs(3 + 4j), c.real, c.conjugate(), complex(1, 2) == c)
for f in (lambda: 1 // 0, lambda: 1 % 0, lambda: 1.0 / 0, lambda: 0 ** -1):
    try: f()
    except ZeroDivisionError as e: print(e)
print(10 .__add__(5), (5).__class__, int.__name__, -3 ** 2, not 1, 1 if 0 else 2, 1 or 2, 0 or [], 1 and 2)
x = 5; x += 1; x *= 3; x //= 2; x **= 2; x %= 50; x <<= 2; x |= 1; x ^= 3; x &= 0xFF; x -= 1; x >>= 1; print(x)
a = b = 3; a, b = b, a + 1; print(a, b); (a, *r), q = [1, 2, 3], 4; print(a, r, q)
from decimal import Decimal
from fractions import Fraction
print(Fraction(1, 3) + Fraction(1, 6), Fraction("0.25"), Fraction(3, 6) * 2)
print(Decimal("0.1") + Decimal("0.2"), Decimal("1.10") * 2)
