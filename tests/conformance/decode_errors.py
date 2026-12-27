# The messages of the decoders for bytes that are no text
for enc in "utf-32", "utf-32-le", "utf-32-be", "utf-16-le", "utf-16-be", "utf-8", "utf-7", "unicode_escape", "raw_unicode_escape":
    for b in b"\x00\xd8\x00\x00", b"\x00\x00\xdf\xff", b"\x00\x00\x11\x00", b"\x00\x11\x00\x00", b"\xff\xff\xff\xff", b"abc", b"\x00\xd8", b"\xed\xa0\x80", b"+2AA-", b"\\U00110000", b"\\ud80":
        try: print(enc, b, ascii(b.decode(enc)))
        except UnicodeDecodeError as e: print(enc, b, e)
