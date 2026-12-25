# native.py STEP: one operation of a package that Odoo wants, with values that do not change. Each step is a program of its own.
import sys, os, json
def out(*a): print(*a)
def origin(name):
    m = sys.modules[name]; f = getattr(m, "__file__", None) or ""
    out("origin", name, f[f.rfind("site-packages") if "site-packages" in f else f.rfind("/site/") + 1:])
def lxml():
    from lxml import etree
    origin("lxml.etree"); t = etree.fromstring("<a x='1'><b>é</b><b n='2'/>t</a>"); out(t.xpath("count(//b)"), t.xpath("//b/@n"), etree.tostring(t))
    x = etree.XSLT(etree.XML('<xsl:stylesheet version="1.0" xmlns:xsl="http://www.w3.org/1999/XSL/Transform"><xsl:template match="/"><r><xsl:value-of select="count(//b)"/></r></xsl:template></xsl:stylesheet>'))
    out(str(x(t)))
    r = etree.RelaxNG(etree.XML('<element name="a" xmlns="http://relaxng.org/ns/structure/1.0"><text/></element>')); out(r.validate(t), r.validate(etree.XML("<a>t</a>")))
    try: etree.fromstring("<a><b></a>")
    except etree.XMLSyntaxError as e: out(type(e).__name__, e)
    from lxml import html; out(html.fromstring("<p>a<br>b</p>").text_content())
def psycopg2():
    import psycopg2, psycopg2.extras, psycopg2.errors, decimal
    origin("psycopg2._psycopg"); c = psycopg2.connect(os.environ["DSN"]); k = c.cursor()
    k.execute("create table c123_t (i int primary key, n numeric, t text, j jsonb, d timestamp, a int[])")
    k.execute("insert into c123_t values (%s,%s,%s,%s,%s,%s)", (1, decimal.Decimal("1.10"), "é'\\", psycopg2.extras.Json({"b": [1, None]}), "2026-01-02 03:04:05.6", [1, 2]))
    k.execute("select * from c123_t"); out(k.fetchall(), [d.name for d in k.description])
    try: k.execute("insert into c123_t values (1)")
    except psycopg2.errors.UniqueViolation as e: out(type(e).__name__, e.pgcode, e.diag.constraint_name)
    c.rollback(); k.execute("select to_regclass('c123_t')"); out("after rollback", k.fetchall()); k.execute("select 0.1::float8, 1e400::numeric > 0, 'NaN'::float8"); out(k.fetchall()); c.close()
def greenlet():
    import greenlet as g
    origin("greenlet"); p = g.getcurrent(); a = g.greenlet(lambda x: [p.switch(x + i) for i in range(3)]); out(a.switch(1), a.switch("x"), a.switch("y"), a.switch("z"), a.dead)
def gevent():
    import gevent, gevent.queue; origin("gevent"); q = gevent.queue.Queue(); r = []
    def w(n): gevent.sleep(0.01 * n); q.put(n)
    gevent.joinall([gevent.spawn(w, n) for n in (3, 1, 2)]); out([q.get() for _ in range(3)])
def pillow():
    from PIL import Image, ImageDraw; import io, hashlib
    i = Image.new("RGB", (40, 30), "white"); ImageDraw.Draw(i).ellipse((5, 5, 30, 25), fill="red"); origin("PIL._imaging"); out(hashlib.sha256(i.tobytes()).hexdigest(), i.resize((10, 8), Image.LANCZOS).tobytes().hex()[:60])
    for f in "PNG", "JPEG", "WEBP": b = io.BytesIO(); i.save(b, f); out(f, len(b.getvalue()), Image.open(io.BytesIO(b.getvalue())).getpixel((17, 15)))
def cryptography():
    from cryptography.hazmat.primitives import hashes, serialization as s; from cryptography.hazmat.primitives.asymmetric import ed25519; from cryptography.fernet import Fernet
    h = hashes.Hash(hashes.SHA256()); h.update(b"a"); out(h.finalize().hex()); origin("cryptography.hazmat.bindings._rust"); k = ed25519.Ed25519PrivateKey.from_private_bytes(bytes(32)); out(k.sign(b"m").hex())
    f = Fernet(b"A" * 43 + b"="); out(f.decrypt(f.encrypt(b"x")))
def openssl():
    from OpenSSL import crypto; k = crypto.PKey(); k.generate_key(crypto.TYPE_RSA, 2048); out(k.bits(), k.check())
def cbor2():
    import cbor2, _cbor2; origin("_cbor2"); out(cbor2.dumps({"a": [1, 2.5, None]}).hex(), cbor2.loads(cbor2.dumps([1, {"b": b"c"}])))
def sass():
    import sass; origin("_sass"); out(sass.compile(string="$a: 1px; b { c { d: $a * 2 } }"))
def markupsafe():
    import markupsafe; import markupsafe._speedups; origin("markupsafe._speedups"); out(markupsafe.escape("<a&'\">"), markupsafe.Markup("%s") % "<")
def ldap():
    import ldap, ldap.dn, ldap.filter; origin("_ldap"); out(ldap.dn.str2dn("cn=a,dc=b"), ldap.filter.escape_filter_chars("a*b"))
    try: ldap.initialize("ldap://127.0.0.1:1").simple_bind_s()
    except ldap.SERVER_DOWN as e: out(type(e).__name__)
def psutil():
    import psutil; p = psutil.Process(); origin("psutil"); out(p.pid == os.getpid(), p.memory_info().rss > 0, psutil.cpu_count() > 0)
def reportlab():
    from reportlab.graphics import barcode; from reportlab.pdfgen import canvas; import io
    d = barcode.createBarcodeDrawing("EAN13", value="4006381333931", format="svg", width=100, height=50); out(len(d.asString("svg")) > 100); b = io.BytesIO(); c = canvas.Canvas(b, invariant=1); c.drawString(9, 9, "a"); c.save(); import hashlib; out(hashlib.sha256(b.getvalue()).hexdigest())
def text():
    import babel.numbers, babel.dates, jinja2, num2words, docutils.core, dateutil.rrule, datetime, werkzeug, zeep, stdnum.ean, openpyxl, xlsxwriter, xlrd, PyPDF2, polib, vobject, ofxparse, qrcode, passlib.context, requests, freezegun, geoip2, usb, serial, rjsmin
    out(babel.numbers.format_currency(1234.5, "EUR", locale="fr_FR"), babel.dates.format_date(datetime.date(2026, 1, 2), "full", locale="fr"))
    out(jinja2.Template("{% for i in x %}{{ i|e }},{% endfor %}").render(x=["<", 2]), num2words.num2words(1234, lang="fr")); out(docutils.core.publish_string("*a*", writer_name="html").__class__.__name__, stdnum.ean.is_valid("4006381333931"))
    out(passlib.context.CryptContext(["pbkdf2_sha512"]).verify("a", "$pbkdf2-sha512$1000$MTIzNDU2Nzg$" + __import__("base64").b64encode(__import__("hashlib").pbkdf2_hmac("sha512", b"a", b"12345678", 1000)).decode().rstrip("=").replace("+", ".")), rjsmin.jsmin("a = 1 ; // b"))
globals()[sys.argv[1]](); print("END")
