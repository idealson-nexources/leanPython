"""pyexpat: handlers that raise, answer something else than a number or change the parser"""
from xml.parsers import expat
DOC = b"""<?xml version='1.0'?><!DOCTYPE r [<!ENTITY e SYSTEM "x"><!ENTITY i "in <b/>text">]>
<r a="1" b="2">one<!-- c --><x y="z"/>&e;two&i;<x/>three<?pi d?></r>"""
def attempt(name, f):
    try: r = f()
    except Exception as e: r = (type(e).__name__, str(e), getattr(e, "code", None))
    print(name, r)
def make(log, **kw):
    p = expat.ParserCreate(**kw)
    p.StartElementHandler = lambda n, a: log.append(("s", n, dict(a) if isinstance(a, dict) else a))
    p.EndElementHandler = lambda n: log.append(("e", n))
    p.CharacterDataHandler = lambda t: log.append(("t", t))
    p.CommentHandler = lambda t: log.append(("c", t))
    p.ProcessingInstructionHandler = lambda t, d: log.append(("p", t, d))
    return p
def end(p, log, name):
    print(name, log, p.ErrorCode, p.CurrentByteIndex, p.buffer_used); log.clear()
# an answer that is no number
for ans in None, "x", 0, 1, True, 2 ** 70, 1.5:
    log = []; p = make(log); p.ExternalEntityRefHandler = lambda *a: ans
    attempt("ext %r" % (ans,), lambda: p.Parse(DOC, False)); end(p, log, "  log")
    attempt("  then", lambda: p.Parse(b"", True)); end(p, log, "  log")
class Bad:
    def __index__(self): raise KeyError("index")
log = []; p = make(log); p.ExternalEntityRefHandler = lambda *a: Bad()
attempt("bad index", lambda: p.Parse(DOC, True)); end(p, log, "  log")
for ans in None, 0, 1:
    log = []; p = make(log); p.NotStandaloneHandler = lambda: ans
    attempt("standalone %r" % ans, lambda: p.Parse(b"<!DOCTYPE r SYSTEM 'y'><r/>", True)); end(p, log, "  log")
# a handler that raises
for which in "StartElementHandler EndElementHandler CharacterDataHandler CommentHandler ProcessingInstructionHandler ExternalEntityRefHandler".split():
    for buf in False, True:
        log = []; p = make(log); p.buffer_text = buf
        def h(*a): log.append(which); raise KeyError(which)
        setattr(p, which, h)
        attempt("raise %s %s" % (which, buf), lambda: p.Parse(DOC, False)); end(p, log, "  log")
        print("  handlers", [n for n in dir(p) if n.endswith("Handler") and getattr(p, n) is not None])
        attempt("  then", lambda: p.Parse(b"<", True)); end(p, log, "  log")
# handlers that change the parser
def change(act, buf=False, which="StartElementHandler", doc=DOC, **kw):
    log = []; p = make(log, **kw); p.buffer_text = buf; old = getattr(p, which)
    def h(*a):
        old and old(*a); act(p, log, a)
    setattr(p, which, h)
    attempt("change", lambda: p.Parse(doc, True)); end(p, log, "  log")
for buf in False, True:
    print("buffer", buf)
    change(lambda p, l, a: setattr(p, "CharacterDataHandler", None), buf)
    change(lambda p, l, a: setattr(p, "CharacterDataHandler", lambda t: l.append(("T", t))), buf)
    change(lambda p, l, a: setattr(p, "EndElementHandler", None), buf)
    change(lambda p, l, a: setattr(p, "StartElementHandler", None), buf)
    change(lambda p, l, a: setattr(p, "ordered_attributes", True), buf)
    change(lambda p, l, a: setattr(p, "DefaultHandler", lambda t: l.append(("d", t))), buf)
    change(lambda p, l, a: setattr(p, "DefaultHandlerExpand", lambda t: l.append(("D", t))), buf)
    change(lambda p, l, a: setattr(p, "buffer_size", 3), buf)
    change(lambda p, l, a: setattr(p, "buffer_text", not buf), buf)
    if not buf: change(lambda p, l, a: setattr(p, "CharacterDataHandler", None), buf, "CharacterDataHandler")
    if not buf: change(lambda p, l, a: setattr(p, "CommentHandler", None), buf, "CharacterDataHandler")
    change(lambda p, l, a: l.append(p.buffer_used), buf, "CharacterDataHandler")
    change(lambda p, l, a: l.append((p.CurrentLineNumber, p.CurrentColumnNumber, p.CurrentByteIndex, p.GetInputContext()[:5])), buf)
    change(lambda p, l, a: p.intern.clear(), buf)
    change(lambda p, l, a: (p.SetBase("b"), l.append(p.GetBase())), buf)
    change(lambda p, l, a: setattr(p, "namespace_prefixes", True), buf, doc=b"<q:r xmlns:q='u' q:a='1'><q:x/></q:r>", namespace_separator=" ")
# the table of names is the program's
d = {"r": "R", "x": 5}
p = expat.ParserCreate(intern=d); log = []; p.StartElementHandler = lambda n, a: log.append((n, a)); p.Parse(b"<r x='1'><x/></r>", True); print(log, d)

# after an error
for doc in b"\n\n<a>\n</b>", b"<a>\n<", b"<a/>\n<b/>", b"x", b"<a>\n &foo; </a>":
    p = expat.ParserCreate()
    for i in range(4):
        attempt("after %r" % doc, lambda: p.Parse(doc if i == 0 else b"\n", i in (0, 3)))
        print("  ", p.ErrorCode, p.ErrorLineNumber, p.ErrorColumnNumber, p.ErrorByteIndex, p.CurrentLineNumber)
# raised in CDATA, namespaces, epilog, prolog
D2 = b"""<?xml version='1.0'?>\n<!-- 0 -->\n<!DOCTYPE r [\n<!ELEMENT r ANY><!ATTLIST r a CDATA 'x'><!NOTATION n SYSTEM 'n'><!ENTITY e 'xx'><!ENTITY u SYSTEM 'u' NDATA n><?q?>]>\n<q:r xmlns:q='u' q:a='1'><![CDATA[a]b\nc]]>&e;&#65;<q:x/>\n<![CDATA[]]></q:r>\n<!-- 1 -->\n<?z y?>\n"""
H = [n for n in dir(expat.ParserCreate()) if n.endswith("Handler")]
for h in H:
    for buf in False, True:
        for ns in None, " ":
            p = expat.ParserCreate(namespace_separator=ns); p.buffer_text = buf; n = 0
            def f(*a):
                raise KeyError("x")
            for g in H:
                if g not in ("DefaultHandler", "DefaultHandlerExpand", h): setattr(p, g, lambda *a: 1)
            setattr(p, h, f)
            attempt("%s %s %s" % (h, buf, ns), lambda: p.Parse(D2, True)); print("  ", p.ErrorCode, p.ErrorLineNumber, p.ErrorColumnNumber, p.ErrorByteIndex)
