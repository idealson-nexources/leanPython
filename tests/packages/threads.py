"""threads.py NAME SECONDS [THREADS]: many threads use one package on the same input objects. threads.sh runs it with both interpreters.

Each thread does the jobs of NAME in turn, from another place each, until the time is over; every result must be the one that the main thread got before. Printed, to be
compared with CPython (SECONDS 0: no threads, but what each job loses of memory): the digest of each result, the results that differed, the exceptions, how sys.getrefcount of each shared object has changed.
On stderr: how many times the jobs were done, and the memory."""
import gc, hashlib, os, sys, threading, time


def digest(x):
    if not isinstance(x, bytes): x = repr(x).encode()
    return hashlib.sha256(x).hexdigest()[:16]


def cryptography():
    from cryptography.hazmat.primitives import hashes, serialization
    from cryptography.hazmat.primitives.asymmetric import padding, rsa
    from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
    from cryptography.hazmat.primitives.ciphers.aead import AESGCM
    from cryptography.fernet import Fernet
    from cryptography.exceptions import InvalidTag
    data, key, nonce, aad = bytes(range(256)) * 400, bytes(range(32)), bytes(12), b"header" * 9
    aead = AESGCM(key); sealed = aead.encrypt(nonce, data, aad)
    f = Fernet(b"MDEyMzQ1Njc4OTAxMjM0NTY3ODkwMTIzNDU2Nzg5MDE="); token = f.encrypt(data)
    private = rsa.generate_private_key(public_exponent=65537, key_size=2048); public = private.public_key(); sig = private.sign(data, padding.PKCS1v15(), hashes.SHA256())
    def sha():
        h = hashes.Hash(hashes.SHA512()); h.update(data); h.update(aad); return h.finalize()
    def ctr():
        e = Cipher(algorithms.AES(key), modes.CTR(bytes(16))).encryptor(); return e.update(data) + e.finalize()
    def bad():
        try: aead.decrypt(nonce, sealed, b"other")
        except InvalidTag as e: return type(e).__name__
    return dict(data=data, key=key, aad=aad, sealed=sealed, token=token, aead=aead, private=private, sig=sig), dict(
        sha=sha, ctr=ctr, seal=lambda: aead.encrypt(nonce, data, aad), open=lambda: aead.decrypt(nonce, sealed, aad), bad=bad, fernet=lambda: f.decrypt(token),
        sign=lambda: private.sign(data, padding.PKCS1v15(), hashes.SHA256()) == sig, verify=lambda: public.verify(sig, data, padding.PKCS1v15(), hashes.SHA256()),
        size=lambda: len(public.public_bytes(serialization.Encoding.DER, serialization.PublicFormat.SubjectPublicKeyInfo)))


def lxml():
    from lxml import etree, html
    data = b"<r xmlns:n='urn:n'>" + b"".join(b"<n:a id='%d'>t%d<b/>&amp;</n:a>" % (i, i % 7) for i in range(300)) + b"</r>"
    text = data.decode(); page = "<p class=x>one<p>two <b>three</b>" * 50; tree = etree.fromstring(data); names = {"n": "urn:n"}
    sheet = etree.XSLT(etree.fromstring("<xsl:stylesheet version='1.0' xmlns:xsl='http://www.w3.org/1999/XSL/Transform' xmlns:n='urn:n'>"
                                        "<xsl:template match='/'><o><xsl:for-each select='//n:a'><i><xsl:value-of select='@id'/></i></xsl:for-each></o></xsl:template></xsl:stylesheet>"))
    find = etree.XPath("//n:a[contains(., 't3')]/@id", namespaces=names)
    def bad():
        try: etree.fromstring(b"<a><b></a>")
        except etree.XMLSyntaxError as e: return str(e)
    def build():
        r = etree.Element("r")
        for i in range(50): etree.SubElement(r, "c", k=str(i)).text = text[i:i + 5].replace("<", "")
        return etree.tostring(r)
    return dict(data=data, page=page, tree=tree, names=names, sheet=sheet, find=find), dict(
        parse=lambda: etree.tostring(etree.fromstring(data)), parse_text=lambda: len(etree.fromstring(text)), same_tree=lambda: etree.tostring(tree), xpath=lambda: list(find(tree)),
        walk=lambda: [e.tag for e in tree.iter()][:200], xslt=lambda: bytes(sheet(tree)), html=lambda: html.tostring(html.fromstring(page)), bad=bad, build=build)


def pillow():
    import io
    from PIL import Image, ImageChops, ImageDraw, ImageFilter
    raw = bytes((i * j) % 256 for i in range(96) for j in range(96 * 3)); im = Image.frombytes("RGB", (96, 96), raw); grey = im.convert("L")
    b = io.BytesIO(); im.save(b, "PNG"); png = b.getvalue()
    def save(form, **o):  # a copy: save() keeps its settings in the image, and two at once mix them, with CPython too (sys.setswitchinterval(1e-6) shows it)
        f = io.BytesIO(); im.copy().save(f, form, **o); return f.getvalue()
    def draw():
        x = im.copy(); ImageDraw.Draw(x).ellipse((5, 5, 60, 70), fill=(1, 2, 3), outline="red"); return x.tobytes()
    def bad():
        try: Image.open(io.BytesIO(raw[:50]))
        except Exception as e: return type(e).__name__
    return dict(raw=raw, im=im, grey=grey, png=png), dict(
        frombytes=lambda: Image.frombytes("RGB", (96, 96), raw).tobytes(), resize=lambda: im.resize((200, 150), Image.LANCZOS).tobytes(), blur=lambda: im.filter(ImageFilter.GaussianBlur(3)).tobytes(),
        rotate=lambda: im.rotate(33, expand=True).tobytes(), open=lambda: Image.open(io.BytesIO(png)).tobytes(), png=lambda: save("PNG"), jpeg=lambda: save("JPEG", quality=80), draw=draw, bad=bad,
        chops=lambda: ImageChops.difference(im, im.transpose(0)).tobytes(), hist=lambda: grey.histogram(), point=lambda: grey.point(lambda v: 255 - v).tobytes())


def numpy():
    import numpy as np
    a = np.random.RandomState(1).normal(size=(120, 120)); v = a.ravel()[::-1]; i = (a * 1000).astype(np.int64); o = np.array([str(x) for x in range(300)], dtype=object); s = o.astype("U5"); m = memoryview(a)
    def bad():
        try: a @ a[:5]
        except ValueError as e: return type(e).__name__
    return dict(a=a, v=v, i=i, o=o, s=s, m=m), dict(
        sort=lambda: np.sort(v).tobytes(), ints=lambda: (i @ i).tobytes(), total=lambda: [float(x) for x in np.add.reduce(a, axis=0)[:9]], fft=lambda: np.round(np.fft.fft(v), 6).shape, unique=lambda: len(np.unique(i)),
        obj=lambda: (o + "x").tolist(), take=lambda: o[[3, 5, 250] * 20].tolist(), char=lambda: np.strings.upper(s).tolist(), where=lambda: np.where(a > 0, a, 0).tobytes(), concat=lambda: np.concatenate([a, a.T]).tobytes(),
        objects=lambda: a[:3, :3].astype(object).tolist(), copy=lambda: np.frombuffer(m, dtype=float).tobytes(), vec=lambda: np.vectorize(lambda x: x + 1)(i[0]).tolist(), bad=bad)


def orjson():
    import orjson
    import datetime, uuid
    obj = {"list": [1, 2.5, None, True, "é\n\"" * 9] * 40, "nested": {str(k): {"v": k, "t": ("a", k)} for k in range(200)}, "d": datetime.date(2026, 12, 24), "u": uuid.UUID(int=5)}
    data = orjson.dumps(obj); text = data.decode()
    class Odd: pass
    odd = Odd()
    def bad():
        try: orjson.loads(b'{"a": [1, 2}')
        except orjson.JSONDecodeError as e: return str(e)
    return dict(obj=obj, items=obj["list"], nested=obj["nested"], data=data, odd=odd), dict(
        dumps=lambda: orjson.dumps(obj), sorted=lambda: orjson.dumps(obj, option=orjson.OPT_SORT_KEYS | orjson.OPT_INDENT_2), loads=lambda: orjson.loads(data) == orjson.loads(text), bad=bad,
        default=lambda: orjson.dumps([odd, odd], default=lambda x: ["odd"]), keys=lambda: list(orjson.loads(text)["nested"])[:50])


def psycopg2():
    import psycopg2, psycopg2.extras, psycopg2.extensions
    dsn = f"host={os.environ['PSYCOPG2_TESTDB_HOST']} user=test dbname=psycopg2_test"
    con = psycopg2.connect(dsn); con.autocommit = True; own = threading.local()
    text, blob, row, many = "é'%\\" * 50, bytes(range(256)) * 40, {"a": 1, "b": "x", "c": None}, [(i, f"n{i}") for i in range(60)]
    def one(q, *p):
        with con.cursor() as c: c.execute(q, *p); return c.fetchall()
    def mine():
        if not hasattr(own, "con"): own.con = psycopg2.connect(dsn)
        with own.con, own.con.cursor(cursor_factory=psycopg2.extras.RealDictCursor) as c:
            c.execute("create temp table if not exists t(a int, b text)"); c.execute("truncate t"); psycopg2.extras.execute_values(c, "insert into t values %s", many); c.execute("select * from t order by a"); return [dict(r) for r in c]
    def bad():
        try: one("select nothing from nowhere")
        except psycopg2.Error as e: return e.pgcode, type(e).__name__
    return dict(con=con, blob=blob, row=row, many=many), dict(
        text=lambda: one("select %s, length(%s)", (text, text)), blob=lambda: bytes(one("select %s::bytea", (blob,))[0][0]), named=lambda: one("select %(a)s, %(b)s, %(c)s", row),
        array=lambda: one("select %s, now() is null, date '2026-12-24'", ([1, 2, None],)), series=lambda: len(one("select g, g::text from generate_series(1, 300) g")), mine=mine, bad=bad,
        quote=lambda: psycopg2.extensions.adapt("a'b").getquoted())


def main():
    name, seconds, count = sys.argv[1], float(sys.argv[2]), int((sys.argv[3:] or [8])[0])
    shared, jobs = globals()[name](); jobs = list(jobs.items()); want = {n: f() for n, f in jobs}; errors, wrong, done = [], [], [0] * count
    for n, x in want.items(): print(name, n, digest(x))
    def refs(): gc.collect(); return {n: sys.getrefcount(x) for n, x in shared.items()}
    if seconds == 0:  # no threads: what each job loses, in bytes each time
        rss = lambda: int(next(l for l in open("/proc/self/status") if l.startswith("VmRSS")).split()[1])
        for n, f in jobs:
            t = time.monotonic(); k = 0
            while k < 100 or time.monotonic() < t + 1: f(); k += 1
            gc.collect(); m = [rss()]
            for _ in range(3):
                for _ in range(k): f()
                gc.collect(); m.append(rss())
            lost = [(y - x) * 1024 // k for x, y in zip(m, m[1:])]; print(name, n, k, "times", lost, "LOSES MEMORY" if min(lost) > 8 else "")
        return
    before = refs(); start = threading.Barrier(count); end = time.monotonic() + seconds
    def work(k):
        start.wait(); i = k
        while time.monotonic() < end:
            n, f = jobs[i % len(jobs)]; i += 1
            try: r = f()
            except BaseException as e: errors.append(f"{n}: {type(e).__name__}: {e}"); continue
            if r != want[n]: wrong.append(n)
            done[k] += 1
    ts = [threading.Thread(target=work, args=(k,)) for k in range(count)]
    for t in ts: t.start()
    for t in ts: t.join()
    del ts; after = refs()
    print("exceptions", len(errors), sorted(set(errors))[:5]); print("wrong results", len(wrong), sorted(set(wrong)))
    print("references", {n: after[n] - before[n] for n in before}); print("every thread worked", all(done))
    m = {l.split(":")[0]: l.split()[1] for l in open("/proc/self/status") if l.startswith(("VmHWM", "VmRSS"))}
    print(f"{sum(done)} jobs, memory {int(m['VmRSS']) // 1024} MB now, {int(m['VmHWM']) // 1024} MB at most", file=sys.stderr)


main()
