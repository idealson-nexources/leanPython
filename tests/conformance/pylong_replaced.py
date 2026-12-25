# The functions of `_pylong` that convert big integers are asked when a program replaces them, from the size where CPython calls them.
import _pylong, sys
sys.set_int_max_str_digits(30000)
calls = []
text, number = _pylong.int_to_decimal_string, _pylong.int_from_string
def t(f):
    try: r = f(); return r if len(repr(r)) < 40 else (type(r).__name__, len(repr(r)))
    except Exception as e: return type(e).__name__ + ": " + str(e)[:90]
_pylong.int_to_decimal_string = lambda n: calls.append(n.bit_length()) or "<%d>" % (n % 10)
_pylong.int_from_string = lambda s: calls.append((len(s), s[:3])) or int("9" * 12)  # a new one: CPython changes its sign in place
for bits in 1000, 29999, 30000, 30001, 30030, 40000, 90000, 100000: print(bits, t(lambda: str(1 << bits)), t(lambda: repr(-1 << bits)))
for n in 100, 6000, 6001, 9000, 30001: print(n, t(lambda: int("3" * n)), t(lambda: int(" -" + "3" * n + " ")), t(lambda: int("3" * n, 16)), t(lambda: int("3" * n + "x")))
print(calls)
_pylong.int_to_decimal_string = lambda n: None
_pylong.int_from_string = lambda s: b"1"
print(t(lambda: str(1 << 50000)), t(lambda: int("1" * 7000)))
_pylong.int_to_decimal_string = _pylong.int_from_string = lambda s: 1 / 0
print(t(lambda: str(1 << 50000)), t(lambda: int("1" * 7000)))
_pylong.int_to_decimal_string, _pylong.int_from_string = text, number
print(t(lambda: str(1 << 50000)), t(lambda: int(str(1 << 50000)) == 1 << 50000))
# the limit is a rough one from there on
for lim in 9100, 20000, 30000: 
    sys.set_int_max_str_digits(lim)
    print(lim, [next(b for b in range(start, start + 4000) if t(lambda: str(1 << b))[0] == "V") for start in [int(lim * 3.3219) - 500]], [k for k in range(-2, 3) if t(lambda: str(10 ** (lim + k)))[0] == "V"])
