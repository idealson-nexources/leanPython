# How deep a source may be nested: CPython's parser counts its functions that run at once, up to 6,000.
import ast, threading

def deepest(f, n):
    compile(f(n), "s", "exec")
    try: compile(f(n + 1), "s", "exec")
    except (SyntaxError, MemoryError) as e: return n, type(e).__name__, e
forms = {
    "not": lambda n: "not " * n + "1",
    "lambda": lambda n: "lambda: " * n + "1",
    "elif": lambda n: "if a:\n x = 1\n" + "elif a == 1:\n x = 2\n" * n + "else:\n x = 3\n",
    "power": lambda n: "1" + "**1" * n,
    "ifexp": lambda n: "1 if a else " * n + "1",
    "parentheses": lambda n: "(" * n + ")" * n,
    "match": lambda n: "match a:\n case b if " + "not " * n + "x: pass",
    "call": lambda n: "g(k=" + "not " * n + "x)",
    "f-string": lambda n: "f'{" + "not " * n + "x}'",
}
for (k, f), n in zip(forms.items(), (5968, 2984, 5959, 2984, 5968, 200, 5967, 5961, 5955)): print(k, *deepest(f, n))
t = threading.Thread(target=lambda: print("in a thread", *deepest(forms["not"], 5968))); t.start(); t.join()

d = {"a": 5}
exec("if a == 0: x = 0\n" + "".join(f"elif a == {i}: x = {-i}\n" for i in range(10, 5000)) + "elif a == 5: x = 'last'\n", d); print(d["x"])
print(eval("not " * 5001 + "a", d), type(ast.parse("not " * 2500 + "a").body[0].value.op))
# an error far down is still told
for s in "not " * 3000 + "= 1", "lambda: " * 2900 + "(", "if a: pass\n" + "elif a: pass\n" * 3000 + "elif a pass\n":
    try: compile(s, "s", "exec")
    except SyntaxError as e: print(e, e.offset)
