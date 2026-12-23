import markupsafe
import markupsafe._speedups as s
from markupsafe import Markup, escape

assert s.__file__.endswith(".so")
assert str(escape("<a href='x'>\"&</a>")) == "&lt;a href=&#39;x&#39;&gt;&#34;&amp;&lt;/a&gt;"
for text in ("é<é", "日本<語>", "\U0001f600&\U0001f600", "x" * 1000 + "<", "", "plain"):
    assert s._escape_inner(text) == (text.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")), text
assert Markup("<b>%s</b>") % "<i>" == "<b>&lt;i&gt;</b>"
assert Markup("<b>x</b> &lt;").striptags() == "x <"

# values that are compared with those of CPython
class Html:
    def __html__(self):
        return "<i>"


for v in ("<a&b>'\"", "", 5, 1.5, None, Html(), Markup("<x>"), "\ud800<", "é" * 3 + "<", "a" * 9 + "\U0001f600>"):
    print(ascii(escape(v)), type(escape(v)).__name__)
m = Markup("<b>%s %d %.2f</b>")
print(m % ("<", 3, 2.5), Markup("{0:>5}{x}").format("<", x="&"), Markup("a") + "<", "<" + Markup("a"), Markup("<b>") * 2, Markup("a,<").split(","), m.unescape(), repr(m[:3]),
      Markup("-").join(["<", Markup("<")]), Markup("&lt;&#39;&eacute;").unescape())
print("ok markupsafe")
