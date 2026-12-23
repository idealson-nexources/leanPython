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
print("ok lxml")
