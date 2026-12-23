"""Names that only a syntax tree can hold: pytest's `-m` and `-k` make some that begin with `$`."""
import ast


class Names:
    def __getitem__(self, name):
        print("get", ascii(name))
        return len(name)


def run(tree, *spaces):
    return eval(compile(ast.fix_missing_locations(ast.Expression(tree)), "<tree>", "eval"), *spaces)


for name in ("$a", "$0", "$!0", "not a name", "$"):
    n = ast.Name(name, ast.Load())
    print(run(n, {}, Names()), run(ast.UnaryOp(ast.Not(), n), {}, Names()), run(n, {name: 7}))
    f = ast.fix_missing_locations(ast.Module([ast.FunctionDef(
        "f", ast.arguments([], [ast.arg(name)], None, [], [], None, []),
        [ast.Return(ast.Tuple([ast.ListComp(ast.BinOp(n, ast.Mult(), ast.Name("x", ast.Load())),
                                            [ast.comprehension(ast.Name("x", ast.Store()), ast.Constant((1, 2)), [], 0)]),
                               ast.Call(ast.Name("locals", ast.Load()), [], [])], ast.Load()))], [])], []))
    space = {}
    exec(compile(f, "<tree>", "exec"), space)
    print(space["f"](3), space["f"].__code__.co_varnames)
