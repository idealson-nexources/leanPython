# starred expressions in an index, prefix u, first line of a bound, order of two errors, context of a part of a group
import ast
class A:
    def __getitem__(self, i): return i
    def __setitem__(self, i, v): print("set", i, v)
a = A(); b = [1, 2]; c = (3,)
print(a[*b or c], a[*[] or c], a[*b and c], a[*b if c else a], a[*b if () else c, 5], a[0, *b or c, 1:2])
a[*b or c] = 4
for s in "a[*b or c]", "a[*a == b]", "a[*lambda: 1]", "a[*not b]", "a[*b if c else d, 1]":
    print(ast.dump(ast.parse(s).body[0].value.slice), ast.unparse(ast.parse(s)))
for s in "a[*]", "a[*b:c]", "a[*b := c]", "a[*b for b in c]":
    try: compile(s, "f", "eval"); print("accepted")
    except SyntaxError as e: print(s, e.msg, e.offset)
print([ast.parse(s).body[0].value.kind for s in ('u""', 'U""', 'u"" ""', 'U"" ""', '"" u""', "u'''a'''")])
def codes(c):
    for k in c.co_consts:
        if hasattr(k, "co_code"): yield k; yield from codes(k)
for s in "def f[\n  T:\n    int\n](): pass", "class A[\n  T: (\n   int, str)\n]: pass", "type X[\n T:\n  int] = \\\n  T":
    print([(k.co_name, k.co_firstlineno) for k in codes(compile(s, "f", "exec"))])
for s in ("def a():\n    return 3\n    await b\n    yield 2", "def a():\n    return 3\n    [x async for x in b]\n    yield 2", "def a():\n    await b\n    return 3\n    yield 2",
          "async def a():\n    return 3\n    yield 2", "def a():\n    return 3\n    yield 2", "def a():\n    return 3\n    (x async for x in b)\n    yield 2"):
    try: compile(s, "f", "exec"); print("accepted")
    except SyntaxError as e: print(e.msg, e.lineno, e.offset)
e = ExceptionGroup("g", [ValueError(1), TypeError(2)])
print(e.split(ValueError)[0].__suppress_context__, e.split(KeyError)[1].__suppress_context__, e.subgroup(ValueError).__suppress_context__, e.derive([KeyError()]).__suppress_context__)
try:
    try: raise ExceptionGroup("g", [ValueError(1), TypeError(2)])
    except* ValueError: pass
except BaseException as x: print(x.__suppress_context__, repr(x))
