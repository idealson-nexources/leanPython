import io

from lxml import etree, html, objectify

root = etree.fromstring("<a><b x='1'>one</b><b x='2'>two<c/>tail</b><!-- n --></a>")
assert root.xpath("sum(//b/@x)") == 3.0
assert root.xpath("//b[@x=$v]/text()", v="2") == ["two", "tail"]
assert etree.tostring(root[0]) == b'<b x="1">one</b>'
e = etree.SubElement(root, "{http://n}d", nsmap={"n": "http://n"}, k="é")
assert e.get("k") == "é"
# how libxml2 writes "é" in an attribute depends on its version
e.set("k", "v")
e.text = "日本"
assert etree.tostring(e, encoding="unicode") == '<n:d xmlns:n="http://n" k="v">日本</n:d>'
root.remove(e)

xslt = etree.XSLT(etree.XML("""
<xsl:stylesheet version="1.0" xmlns:xsl="http://www.w3.org/1999/XSL/Transform">
  <xsl:param name="p"/>
  <xsl:template match="/"><r p="{$p}"><xsl:for-each select="//b"><i><xsl:value-of select="@x"/></i></xsl:for-each></r></xsl:template>
</xsl:stylesheet>"""))
assert str(xslt(root, p="'v'")).endswith('<r p="v"><i>1</i><i>2</i></r>\n')

ns = etree.FunctionNamespace("http://f")
ns["up"] = lambda ctx, nodes: nodes[0].text.upper()
assert root.xpath("f:up(//b)", namespaces={"f": "http://f"}) == "ONE"

schema = etree.XMLSchema(etree.XML("""
<xs:schema xmlns:xs="http://www.w3.org/2001/XMLSchema"><xs:element name="n" type="xs:integer"/></xs:schema>"""))
assert schema.validate(etree.XML("<n>1</n>")) and not schema.validate(etree.XML("<n>x</n>"))
assert "xs:integer" in str(schema.error_log)

try:
    etree.fromstring("<a><b></a>")
except etree.XMLSyntaxError as err:
    assert err.lineno == 1 and "mismatch" in err.msg
else:
    raise AssertionError

events = [(k, x.tag) for k, x in etree.iterparse(io.BytesIO(b"<a><b/><b/></a>"), events=("start", "end"))]
assert events == [("start", "a"), ("start", "b"), ("end", "b"), ("start", "b"), ("end", "b"), ("end", "a")]


class Target:
    def __init__(self):
        self.out = []

    def start(self, tag, attrib):
        self.out.append(tag)

    def data(self, data):
        self.out.append(data)

    def close(self):
        return self.out


assert etree.fromstring("<a>x<b/></a>", etree.XMLParser(target=Target())) == ["a", "x", "b"]
page = html.fromstring("<p>Hello <a href='/x'>link</a><br>bye")
page.make_links_absolute("http://h/")
assert [l[2] for l in page.iterlinks()] == ["http://h/x"] and page.text_content() == "Hello linkbye"
o = objectify.fromstring("<r><n>3</n><n>4</n><s>t</s></r>")
assert o.n + o.n[1] == 7 and o.s == "t"

# values that are compared with those of CPython
from decimal import Decimal

from lxml.builder import E, ElementMaker

M = ElementMaker(namespace="http://m", nsmap={"m": "http://m"})
print(etree.tostring(E.p("a", E.b("c", id="1"), "d", {"class": "k"})), etree.tostring(M.x(M.y("1"), "t")))
doc = etree.fromstring("<r a='1' b='2.5'><i>1</i><i>2</i><!--c--><?pi x?>t<e:n xmlns:e='http://u'>é</e:n></r>")
for path in ("count(//i)", "sum(//i) div 4", "string(/r/@b)", "boolean(//z)", "//i[last()]/text()", "/r/@*", "name(/r/*[3])", "number('x')", "//i | //z",
             "//comment()", "string-length(string(/r))", "//i[. > 1]", "normalize-space(' a  b ')"):
    v = doc.xpath(path)
    print(path, type(v).__name__, [x if isinstance(x, str) else x.tag if isinstance(x.tag, str) else str(x) for x in v] if isinstance(v, list) else repr(v))
print(dict(doc.attrib), doc.attrib.items(), doc.get("b"), float(doc.get("b")) * 2, len(doc), doc[4].nsmap, etree.QName(doc[4]).localname, doc[1].tail, doc[3].tail)
print(etree.tostring(doc, pretty_print=True), etree.tostring(doc, encoding="utf-16")[:6], etree.tostring(doc, method="text", encoding="unicode"))
print(etree.tostring(doc, method="c14n"), doc.getroottree().getpath(doc[1]), doc.find("{http://u}n").text, [x.tag for x in doc.iter("i")])
for bad in ("<a>", "<a b=1/>", "", "<a/><b/>", "<a>&x;</a>"):
    try:
        etree.fromstring(bad)
    except etree.XMLSyntaxError as err:
        print(type(err).__name__, err.position, err.code)
o = objectify.fromstring("<r><i>3</i><f>2.5</f><b>true</b><s>x</s><e/><i>4</i><l>99999999999999999999</l></r>")
for v in (o.i, o.f, o.b, o.s, o.e, o.l):
    print(type(v).__name__, repr(v.pyval), str(v))
print(o.i + 1, 1 + o.i, o.i * o.f, o.f / 2, -o.f, o.i < o.f, o.s + "y", "y" + o.s, int(o.i), float(o.f), hash(o.i) == hash(3), bool(o.b), [int(x) for x in o.i],
      o.i % 2, o.f ** 2, abs(o.i), "%d %.2f" % (o.i, o.f))
o.n = Decimal("1.5")
o.m = 7
print(etree.tostring(o), o.m == 7, objectify.dump(o))
h = html.fromstring("<form action=/f><input name=a value=1><select name=s><option value=x selected>X</select><p class='u v'>&eacute;</form>")
print(dict(h.fields), h.action, h.method, h.xpath("//p")[0].get("class"), html.tostring(h), h.form_values())
rng = etree.RelaxNG(etree.XML("<element name='a' xmlns='http://relaxng.org/ns/structure/1.0'><oneOrMore><element name='b'><text/></element></oneOrMore></element>"))
print(rng.validate(etree.XML("<a><b/></a>")), rng.validate(etree.XML("<a/>")), etree.DTD(io.StringIO("<!ELEMENT a (b)><!ELEMENT b EMPTY>")).validate(etree.XML("<a><b/></a>")))
print("ok lxml")
