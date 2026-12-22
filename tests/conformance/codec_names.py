# Names of encodings and error handlers must be valid text without zeros.
import codecs

bad = "utf-8\udce2"
for f in (
    lambda: b"a".decode(bad),
    lambda: "a".encode(bad),
    lambda: str(b"a", bad),
    lambda: bytes("a", bad),
    lambda: codecs.lookup(bad),
    lambda: b"\xff".decode("utf-8", bad),
    lambda: b"a".decode("utf\0-8"),
    lambda: codecs.lookup("utf\0-8"),
):
    try:
        print(f())
    except Exception as e:
        print(type(e).__name__, ascii(str(e)))
