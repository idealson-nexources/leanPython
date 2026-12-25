# Error handlers of codecs that change while they work, or under the names that CPython knows by itself. In a call of a codec the handler is looked for
# once, at the first error (at each error by the codecs of East Asia), and one exception serves for all the errors.
import codecs
def show(n, f):
    try: r = f()
    except Exception as e: r = f"{type(e).__name__}: {e}"
    print(n, ascii(r))
log = []
def one(e): codecs.register_error("h", two); log.append(("one", e.start, e.end, e)); return "1", e.end
def two(e): log.append(("two", e.start, e.end, e)); return "2", e.end
T = "a\xe9b\xe9\u20acc\ud800d\U0001f600"
enc = "ascii latin-1 utf-8 utf-16 utf-32 cp1252 koi8-r utf-7 raw_unicode_escape unicode_escape charmap shift_jis gb18030 iso2022_jp euc_kr big5 hz".split()
B = b"a\xffb\xfe\xfec\x81d\\xZ\\u12"
def run(n, f):
    log.clear(); codecs.register_error("h", one); show(n, f)
    print("   ", [l[:3] for l in log], "objects:", len({id(l[3]) for l in log}), "last:", [(l[3].start, l[3].end) for l in log])
for c in enc:
    run("encode " + c, lambda: T.encode(c, "h"))
    run("decode " + c, lambda: B.decode(c, "h"))
run("charmap", lambda: codecs.charmap_encode(T, "h", {97: 65}))
run("charmap map", lambda: codecs.charmap_encode(T, "h", codecs.charmap_build("".join(map(chr, range(65, 65 + 256))))))
run("charmap decode", lambda: codecs.charmap_decode(B, "h", {97: "A"}))
run("charmap decode str", lambda: codecs.charmap_decode(B, "h", "abc"))
run("utf-16 decode", lambda: b"a\x00\x00\xd8b\x00\x00\xdcc\x00\x00".decode("utf-16-le", "h"))
run("utf-32 decode", lambda: b"a\x00\x00\x00\x00\xd8\x00\x00b\x00\x00\x11cc".decode("utf-32-le", "h"))
run("utf-7 decode", lambda: b"a+AA-b\xff+//c\xfe+".decode("utf-7", "h"))
run("utf-8 decode", lambda: b"a\xffb\xe2\x82c\xc0\xaf".decode("utf-8", "h"))
run("unicode_escape", lambda: b"a\\xZb\\u12c\\N{nothing}\\U00110000".decode("unicode_escape", "h"))
run("raw", lambda: b"a\\u12c\\U00110000".decode("raw_unicode_escape", "h"))
# names that CPython knows by itself
def mine(e): log.append(("mine", e.start, e.end, e)); return "M", e.end
for n in "strict ignore replace backslashreplace xmlcharrefreplace namereplace surrogateescape surrogatepass".split():
    old = codecs.lookup_error(n); codecs.register_error(n, mine)
    try:
        for c in "ascii latin-1 utf-8 utf-16 utf-32 cp1252 charmap utf-7 raw_unicode_escape unicode_escape shift_jis".split():
            for what, f in ("encode", lambda: T.encode(c, n)), ("decode", lambda: B.decode(c, n)):
                log.clear(); show(f"{n} replaced, {what} {c}", f); print("   ", [l[:3] for l in log])
    finally: codecs.register_error(n, old)
