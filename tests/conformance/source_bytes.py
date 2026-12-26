# source given as bytes that are not UTF-8: zeros, comments, where the error is; the error of a method that lacks an attribute
import ast, os, sys, tempfile, types
def say(f):
    try: print(f())
    except Exception as e: print(type(e).__name__, e.args)
for b in b"\xff\0", b"\0\xff", b"x\n\xff\n\0", b"# coding: foo\n\0", "# coding: ascii\n".encode("utf-16"), b"a\0":
    for f in (lambda: compile(b, "f", "exec"), lambda: ast.parse(b), lambda: exec(b), lambda: eval(b), lambda: compile(bytearray(b), "f", "eval"), lambda: compile(memoryview(b), "f", "single")): say(f)
for b in (b"\xff", b"'\xff'", b"'abc\xff'", b"x = 'abc\xffde' + 1", b"x = '\xc3\xa9\xff'", b"r'ab\xff'", b"'ab' 'c\xff'", b"ab\xff", b"x = ab\xff + 1", b"def f():\n  return 'a\xff'", b"f(a, 'b\xff')", b"\xc3\xa9 = \xff",
          b"x = 1\n\xff\ny = 2", b"# coding: ascii\n\xe9", b"# coding: foo\nx", b"\xef\xbb\xbf# coding: latin-1\nx", b"# \xe9\nx = '\xe9'"):
    say(lambda: compile(b, "f", "exec"))
for b in b"x = 1 # \xff", b"# \xe9t\xe9\nx = 2\n# \xff", b"'''\n#'''; x = 3 # \xe9 '''", b"y = '#\\'' # \xe9\nx = 4", b"def f(): # \xe9\n    # \xe8\n    return '\xc3\xa9' # \xe9\nx = f()", b"# coding: latin-1\nx = '\xe9' # \xe9":
    d = {}; exec(b, d); print(ascii(d["x"]))
with tempfile.TemporaryDirectory() as d:
    sys.path.insert(0, d); sys.dont_write_bytecode = True
    for n, b in ("comment", b"# \xe9crit en latin-1\nx = 5\n"), ("name", b"x = 1\ny\xff\n"), ("zero", b"x = 1\n\0"), ("coded", b"# coding: latin-1\nx = '\xe9'\n"):
        with open(os.path.join(d, "bytes_" + n + ".py"), "wb") as f: f.write(b)
        try: print(ascii(__import__("bytes_" + n).x))
        except SyntaxError as e: print(e.msg, e.lineno, e.offset, e.end_offset, e.text)
class C:
    def f(self): pass
    @classmethod
    def g(cls): pass
class K:
    def __call__(self): pass
for m in C().f, C.g, types.MethodType(K(), 1), types.MethodType(len, []), [].append, "".__add__, types.MethodType(C().f, 2), types.MethodType(int, 2):
    try: m.zork
    except AttributeError as e: print(e, e.name, e.obj is m, e.obj is getattr(m, "__func__", 0))
    try: m.zork = 1
    except AttributeError as e: print(e)
