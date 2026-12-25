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

# Where there is nothing to decode no codec is looked for, but the names must be valid; nothing to encode is another matter.
for f in (
    lambda: b"".decode("nope"),
    lambda: b"".decode("utf-8", "nope"),
    lambda: bytearray().decode("nope"),
    lambda: str(b"", "nope"),
    lambda: str(memoryview(b""), "nope", "nope"),
    lambda: str(bytearray(), errors="nope"),
    lambda: b"".decode(bad),
    lambda: str(b"", "utf\0-8"),
    lambda: codecs.decode(b"", "nope"),
    lambda: "".encode("nope"),
    lambda: "".encode("utf-8", "nope"),
    lambda: bytes("", "nope"),
):
    try:
        print(repr(f()))
    except Exception as e:
        print(type(e).__name__, ascii(str(e)))
