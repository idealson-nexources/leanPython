import _imp
import sys
import frozen

names = []
for i, name, package, code in frozen.tables():
    names.append(name)
    print(i, name, package, type(code).__name__, code.co_name, code.co_filename, code == _imp.get_frozen_object(name))
print(names == _imp._frozen_module_names())
space = {"__name__": "again"}
exec(next(t[3] for t in frozen.tables() if t[1] == "stat"), space)
print(space["S_ISDIR"](0o40755), space["filemode"](0o100644))
for name in "stat", "json", "nothing", "__hello_alias__", "__phello__":
    old = sys.modules.get(name)
    print(name, frozen.load(name), sys.modules.get(name) is old, type(sys.modules.get(name)).__name__)
print(sys.modules["__phello__"].__path__, hasattr(sys.modules["__phello__"], "__file__"), sys.modules["__phello__"].__origname__)
