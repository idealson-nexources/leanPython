# a bytearray that a view looks at keeps its size, also with += and *=
a = bytearray(b"xyz"); m = memoryview(a)
def t(name, f):
    try: f(); print(name, "ok", a)
    except BufferError as e: print(name, e)
def add(x):
    global a; a += x
def mul(n):
    global a; a *= n
t("+= b''", lambda: add(b"")); t("+= b'u'", lambda: add(b"u")); t("+= itself", lambda: add(m)); t("*= 1", lambda: mul(1)); t("*= 2", lambda: mul(2)); t("*= 0", lambda: mul(0))
m.release(); t("+= b'u'", lambda: add(b"u")); t("*= 2", lambda: mul(2))
# what is not bytes says itself how it adds, multiplies and compares
import array
x = array.array("b", b"ab"); print(b"ab" == x, x == b"ab", bytearray(b"ab") == x, bytearray(b"ab") != x, bytearray(b"ab") < array.array("b", b"b"), 2 * x)
for f in (lambda: b"a" + x, lambda: bytearray(b"a") + x, lambda: x + b"a", lambda: b"ab" < x, lambda: 2 * memoryview(b"a"), lambda: b"a" + memoryview(b"b")):
    try: print(f())
    except TypeError as e: print(e)
