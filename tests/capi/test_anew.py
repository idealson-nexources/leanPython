import sys, anew
sys.set_int_max_str_digits(0)
def say(name, *args):
    for a in args or (None,):
        was = repr(a); r = getattr(anew, name)(a)
        # twice: the value is kept, and that of the argument did not change
        print(name, repr(r), repr(r), type(r).__name__, *(["argument changed", was, a] if repr(a) != was else []))
N = 300, 123456789, -123456789, 2**40, -2**40, 2**62, -2**62, -47393996303418497800, 10**60, -10**60
for n in "int_new1", "int_new2", "int_new4", "int_bytes", "int_bytes12", "int_long", "int_llong", "int_ull", "int_text", "int_double", "float_new", "complex_new": say(n)
say("int_copy", *N, 5, 0, -5, 256); say("int_copy_digit", *N)
say("int_copy_last", *N)
for bits in *range(28, 34), *range(58, 68), *range(88, 100), *range(118, 130), 239, 240, 241, 256, 300, 5000:  # digits of 30 bits, words of 64
    for x in 2**bits, 2**bits - 1, -2**bits, 2**bits // 3, 1 - 2**bits: say("int_copy_digit", x); say("int_copy", x); say("int_copy_last", 5 * x)
say("int_neg", *N); say("int_add", *N); say("int_shift", 300, 100)
say("float_add", 1.25); say("complex_add", 1 + 2j); print(anew.later(repr), anew.later(lambda x: x == abs(x)))
a = -2**40; b = anew.int_copy(a); print(a is b, a, b, -a == b, hash(b) == hash(2**40), {2**40: 1}[b], b + 1, a + 1)
for n in "bytes_null", "bytes_size", "bytes_string", "bytes_resize", "str_ascii", "str_latin1", "str_two", "str_four", "str_size", "str_resize": say(n)
for n in "bytes_utf8", "bytes_ascii", "bytes_latin1": say(n, "text of ours")
say("str_copy", "abcdef", "éabcdef", "\u20acabcdef", "\U0001f600abcdef")
for n in "tuple_new", "tuple_build", "list_new", "bytearray_new", "bytearray_null": say(n)
say("tuple_pack", "x"); say("tuple_slice", (1, 2, 3, 4, 5, 6)); say("tuple_list", [1, 2, 3]); say("tuple_seq", [1, 2, 3], range(5)); say("tuple_add", (1, 2)); say("tuple_resize", "x")
say("list_seq", (1, 2, 3)); say("list_slice", [1, 2, 3, 4, 5, 6])
