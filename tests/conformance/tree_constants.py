# The constants of a tree made by a program are the very objects that the code gives; names are normalized by the function that stands in `unicodedata`.
import ast, unicodedata


def back(value, mode="exec"):
    if mode == "eval":
        tree = ast.fix_missing_locations(ast.Expression(body=ast.Constant(value=value)))
        return eval(compile(tree, "<string>", "eval"))
    tree = ast.parse("def f(): return 123\nx = f()")
    old = tree.body[0].body[0].value
    tree.body[0].body[0].value = ast.copy_location(ast.Constant(value=value), old)
    ns = {}
    exec(compile(tree, "<string>", "exec"), ns)
    return ns["x"]


for value in (None, True, ..., 5, 2.5, 1j, "ab", b"abc", (), (1, 2), (1, (2, "x")), frozenset(), (1.0, -0.0), (0.0,), (-0.0,), (True, 1), (1, True)):
    print(repr(value), back(value) is value, back(value, "eval") is value)
for value in frozenset({7}), (1, frozenset({"a"})):
    print(value, back(value) == value, type(back(value)))


def attempt(source):
    try:
        ns = {}
        exec(compile(source, "<s>", "exec"), ns)
        return sorted(k for k in ns if k != "__builtins__")
    except Exception as e:
        return type(e).__name__, str(e)


old = unicodedata.normalize
print(attempt("ﬁ = 1"))
asked = []
def mine(form, text):
    asked.append((form, text))
    return old(form, text)
unicodedata.normalize = mine
print(attempt("ﬁ = 1\nabc = 'ﬁ'\ng = f'{ﬁ}'"), asked[:1])
unicodedata.normalize = lambda *a: None
print(attempt("ﬁ = 1"), attempt("a = 'é'"))
unicodedata.normalize = lambda *a: "other"
print(attempt("ﬁ = 1"))
def bad(*a): raise KeyError("no")
unicodedata.normalize = bad
print(attempt("ﬁ = 1"))
unicodedata.normalize = old
print(attempt("ﬁ = 1"))

# also those that no name could be
for value in 12345, 10 ** 20, "a b", "".join(["a", " c"]), float("nan"), complex("1+2j"), (1000, "x y"):
    print(value, back(value) is value, back(value, "eval") is value)
