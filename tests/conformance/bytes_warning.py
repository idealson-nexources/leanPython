# options -b and -bb: bytes compared with text or numbers, or made into text
import io, os, subprocess, sys, warnings

if len(sys.argv) < 2:
    env = {k: v for k, v in os.environ.items() if k != "PYTHONWARNINGS"}
    for options in [], ["-b"], ["-bb"]:
        print("==", *options, flush=True)
        subprocess.run([sys.executable, *options, __file__, "child"], env=env)
        p = subprocess.run([sys.executable, *options, "-c", "print('a' == b'a')\nprint(b'a')"], env=env, capture_output=True, text=True)
        print(p.returncode, p.stdout.split("\n"), p.stderr.strip().split("\n")[-1])
    sys.exit()


class S(str): pass
class B(bytes): pass
class I(int): pass
class BA(bytearray): pass
class Own(bytes):
    def __eq__(self, other): return "mine"
    def __str__(self): return "text"
class Named(bytes):
    def __repr__(self): return "named"
def show(name, f):
    with warnings.catch_warnings(record=True) as w:
        warnings.simplefilter("always")
        try: r = f()
        except Exception as e: r = type(e).__name__ + ": " + str(e)
    print(name, "->", repr(r), *[f"[{x.category.__name__}: {x.message}, line {x.lineno}]" for x in w])
a, b, ba, n = "a", b"a", bytearray(b"a"), 97
print(sys.flags.bytes_warning, [f[2].__name__ for f in warnings.filters if f[2] is BytesWarning])
for x in """a == b;b == a;a != b;a == ba;ba == a;ba != a;b == n;n == b;b == True;b != n;ba == n;n == ba;b == 1.5;b == None;b == ba;a < b;b < n;b == b'b';ba == b'b'
a in [b];b in [a];b in (a,);[a] == [b];(a,) == (b,);[b].index(a);[b].count(a);[a].remove(b);max([a, b], key=lambda x: 1);a is b
S(a) == b;b == S(a);B(b) == a;a == B(b);B(b) == S(a);S(a) != B(b);I(97) == b;b == I(97);BA(b) == a;a == BA(b);Own(b) == a;a == Own(b)
str(b);str(ba);str(B(b));str(BA(b));str(Own(b));str(Named(b));Named(b).__str__();str(b, 'ascii');repr(b);ascii(b);f'{b}';f'{b!r}';f'{b!s}';f'{ba}';f'{b:>5}'
'%s' % b;'%r' % b;'%s' % ba;'%s%s' % (b, b);b'%s' % b;'{}'.format(b);'{!s}'.format(b);'{!r}'.format(b);format(b);format(b, '')
b.__str__();ba.__str__();bytes.__str__(b);object.__str__(b);b.__eq__(a);a.__eq__(b);b.__ne__(a);b.__eq__(n);n.__eq__(b);ba.__eq__(a);ba.__eq__(n);b.__lt__(a)
str([b]);print(b, file=io.StringIO());memoryview(b) == a;a == memoryview(b);str(ValueError(b));str(KeyError(b));os.fspath(b);b.decode() == a""".replace("\n", ";").split(";"):
    show(x, lambda: eval(x))
def f(x):
    if x == "a": return 1
    if x in ("a", 97, b"b"): return 2
    while x != "a": return 3
show("branches", lambda: f(b))
with warnings.catch_warnings():
    warnings.simplefilter("error")
    try: b == a
    except BytesWarning as e: print("raised:", e)
    try: print([1, a, 2].index(b))
    except (BytesWarning, ValueError) as e: print(type(e).__name__, e)
