# Sets as constants of trees made by hand, also when the code is looked at.
import ast


def go(v, look):
    tree = ast.parse("x = 123")
    tree.body[0].value = ast.copy_location(ast.Constant(value=v), tree.body[0].value)
    code = compile(tree, "<string>", "exec")
    if look:
        print(sorted(type(c).__name__ for c in code.co_consts), v in code.co_consts)
    ns = {}
    exec(code, ns)
    return ns["x"] == v and type(ns["x"]) is type(v)


values = [None, 5, b"", frozenset(), frozenset({1}), frozenset("set"), (1, frozenset({2, 3})), frozenset({frozenset({1}), (2, frozenset())})]
print([go(v, False) for v in values])
import dis
print([go(v, False) for v in values])
print([go(v, True) for v in values])
