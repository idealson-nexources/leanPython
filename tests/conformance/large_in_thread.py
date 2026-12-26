"""Large data given to functions written in C by CPython, in a thread, whose stack is small."""
import bz2, gzip, io, json, lzma, random, threading, zlib

r = random.Random(5)
noise = r.randbytes(400_000)
letters = bytes(r.choices(b"abcdefgh", k=400_000))


def packed():
    for data in noise, letters, b"ab" * 200_000:
        for level in 1, 6, 9:
            assert zlib.decompress(zlib.compress(data, level)) == data
        c = zlib.compressobj()
        assert zlib.decompress(c.compress(data) + c.flush()) == data
        assert gzip.decompress(gzip.compress(data)) == data
        assert bz2.decompress(bz2.compress(data)) == data
        for form in lzma.FORMAT_XZ, lzma.FORMAT_ALONE:
            whole = lzma.compress(data, form, preset=1)
            assert lzma.decompress(whole) == data
            d = lzma.LZMADecompressor()
            assert b"".join(d.decompress(whole[i:i + 5000]) for i in range(0, len(whole), 5000)) == data
        assert lzma.LZMAFile(io.BytesIO(whole)).read() == data
    return "as before"


def bad_bytes():
    out = []
    for name in "gbk big5 shift_jis euc_jp euc_kr gb18030 cp949 hz johab iso2022_jp".split():
        for errors in "replace", "ignore", "backslashreplace":
            n = 300_000 if errors != "backslashreplace" else 20_000
            text = (b"\xff" * n + b"a\x81").decode(name, errors)
            out.append((name, errors, len(text), text[-6:]))
        d = __import__("codecs").getincrementaldecoder(name)("replace")
        out.append((name, len(d.decode(b"\xff" * 300_000 + b"\x81")), d.decode(b"", True)))
    return out


def bad_text():
    return [(n, len(("\ud800" * 300_000).encode(n, "replace"))) for n in "gbk big5 shift_jis euc_jp gb18030".split()]


def texts():
    return len(json.loads('"' + "\\n\\u00e9" * 300_000 + '"')), len(json.dumps("é\n" * 300_000))


for f in packed, bad_bytes, bad_text, texts:
    def run():
        result = f()
        for line in result if isinstance(result, list) else [result]:
            print(f.__name__, line)
    t = threading.Thread(target=run)
    t.start()
    t.join()
