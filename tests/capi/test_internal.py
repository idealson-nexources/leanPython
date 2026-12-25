import ast
import itertools
import threading
import time
import internal


def show(f, *a):
    try:
        print(f.__name__, a, ascii(f(*a)))
    except Exception as e:
        print(f.__name__, a, type(e).__name__, ascii(str(e)))


for odd in 0, 1:
    for n in 0, 1, 7, 8, 9, 40, 300:
        print(odd, n, internal.table(odd, n))
print(hash(str(internal.table(0, 1500))) == hash(str(internal.table(0, 1500))))

parts = ["", ".", "..", "a", "b.c", "...", ".x"]
for k in range(4):
    for t in itertools.product(parts, repeat=k):
        for s in "/".join(t), "/" + "/".join(t):
            for sized in 0, 1:
                print(s, internal.normpath(s, sized))
for s in ["a\0b/../c", "x\0/./y", "é/../ü/", "//a", "///a", "////", "//", "./", ".//./a"]:
    show(internal.normpath, s, True)
    show(internal.normpath, s, False)

for errors in None, "strict", "surrogateescape", "surrogatepass", "replace", "ignore", "backslashreplace", "xmlcharrefreplace", "other":
    show(internal.handler, errors)
    for s in "", "abc", "é€😀", "a\udc80b", "é\udcff", "\ud800", "x\udfff", "\udc7f":
        show(internal.encode, s, errors, 1)
    for b in b"", b"abc", "é€😀".encode(), b"a\x80b", b"\xc3", "é".encode() + b"\xe2\x82", b"\xed\xa0\x80x", b"x\xf5", b"\xc0\x80", b"\xf0\x9f\x98", b"\xf4\x90\x80\x80":
        show(internal.decode, b, errors, 1)
for a, b in [("", ""), ("", "a"), ("a", "A"), ("Apple", "Aple"), ("Banana", "B@n@n@"), ("Cherry", "Cherry!"), ("---0---", "------"), ("abc", "y"), ("aa", "bb"),
             ("aaaaa", "AAAAA"), ("wxyz", "wXyZ"), ("wxyz", "wXyZ123"), ("Python", "Java"), ("Java", "C#"), ("AbstractFoobarManager", "abstract_foobar_manager"),
             ("CPython", "PyPy"), ("CPython", "pypy"), ("AttributeError", "AttributeErrop"), ("AttributeError", "AttributeErrorTests"), ("ABA", "AAB"), ("é", "e"),
             ("a" * 41, "b" * 41), ("x" + "a" * 60, "x" + "a" * 61), ("a\ud800", "b")]:
    for most in (), (0,), (1,), (3,), (8,):
        show(internal.cost, a, b, *most)
        show(internal.cost, b, a, *most)

done = []
def step():
    done.append(threading.current_thread() is threading.main_thread())
print(internal.pending(step))
time.sleep(0.01)
print(done)
def bad():
    raise KeyError("from a call")
try:
    internal.pending(bad)
    for i in range(1000): time.sleep(0)
except KeyError as e:
    print(repr(e))
threads = [threading.Thread(target=lambda: [internal.pending(step) for i in range(5)]) for t in range(4)]
for t in threads: t.start()
for t in threads: t.join()
time.sleep(0.01)
print(len(done))
print(internal.fill())
class Six:
    def __index__(self): return 0
print(internal.lookup(Six()))
for i in 0, True, -1, 5, 2 ** 70, "0", None:
    show(internal.lookup, i)

plain = internal.config({})
print(sorted(plain))
print(internal.isolated())
new = internal.config({"argv": ["a", "é"], "verbose": 3, "hash_seed": 77, "program_name": "me", "home": None})
print({k: v for k, v in new.items() if v != plain[k]})
for change in {"argv": "x"}, {"verbose": "1"}, {"verbose": 2 ** 40}, {"program_name": 4}, {"hash_seed": -1}, {"argv": [1]}, {"_config_init": 9}, {"argv": [None]}:
    show(internal.config, change)
print({k: sorted(v) for k, v in internal.configs().items()})

for text, mode in [("x = 1\nif x: print('y', x)", 0), ("a + 2", 1)]:
    tree = ast.parse(text, mode=["exec", "eval"][mode])
    code, meta = internal.codegen(tree, 0, mode)
    print([i if isinstance(i, int) else tuple(i) for i in code])
    print(meta)
    print(internal.codegen(tree, -1, mode) == (code, meta))
show(internal.codegen, 5, 0, 0)

code, meta = internal.codegen(ast.parse("t = 0\nfor i in 1, 2, 3:\n    if i != 2: t += i * 10\n"), 0, 0)
consts = [k[1] if type(k) is tuple else k for k in meta["consts"]]
code = internal.optimize(code, consts, 0)
print(len(code), consts)
names = tuple(meta[k] for k in ("names", "varnames", "cellvars", "freevars"))
got = internal.assemble("<file>", code, ("unit", "a.unit", {(type(k), k) if type(k) is tuple else k: i for i, k in enumerate(consts)}, *names, {}), 0, 1)
print(got.co_name, got.co_qualname, got.co_filename, got.co_names, got.co_consts, got.co_stacksize, got.co_code.hex(), list(got.co_lines()))
space = {}
exec(got, space)
print(space["t"], space["i"])
