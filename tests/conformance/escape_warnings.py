# What is said of the first invalid escape, by each way that reads escapes.
import codecs
import pickle
import warnings


def show(f, *a):
    with warnings.catch_warnings(record=True) as w:
        warnings.simplefilter("always")
        try:
            r = f(*a)
        except Exception as e:
            r = type(e).__name__, str(e)
    print(a, ascii(r), [(x.category.__name__, str(x.message)) for x in w])


for s in [rb"a\d\q", rb"\400\d", rb"\8", b"\\\xe9", rb"\x41\n", rb"\N{a\d}\q"]:
    show(codecs.unicode_escape_decode, s, "replace")
    show(codecs.escape_decode, s)
    show(pickle.loads, b"S'" + s + b"'\n.")
