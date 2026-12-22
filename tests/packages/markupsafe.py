import markupsafe
import markupsafe._speedups as s
from markupsafe import Markup, escape

assert s.__file__.endswith(".so")
assert str(escape("<a href='x'>\"&</a>")) == "&lt;a href=&#39;x&#39;&gt;&#34;&amp;&lt;/a&gt;"
for text in ("é<é", "日本<語>", "\U0001f600&\U0001f600", "x" * 1000 + "<", "", "plain"):
    assert s._escape_inner(text) == (text.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")), text
assert Markup("<b>%s</b>") % "<i>" == "<b>&lt;i&gt;</b>"
assert Markup("<b>x</b> &lt;").striptags() == "x <"
print("ok markupsafe")
