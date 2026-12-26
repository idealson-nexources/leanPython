import dis, traceback, weakref
from empty import empty

names = [n for n in dir(empty("f", "n", 1)) if n.startswith("co_") and n not in ("co_lines", "co_positions")]
seen = []
for args in ("a.py", "f", 1), ("a.py", "f", 1), ("a.py", "f", 2), ("a.py", "g", 1), ("b.py", "f", 1), ("a.py", "f", 0), ("é.py", "ü", 70000), ("é.py", "ü", 70000):
    c = empty(*args)
    print(args, [getattr(c, n) for n in names], list(c.co_lines()), list(c.co_positions()), c)if "0x" not in repr(c) else print(args, [getattr(c, n) for n in names], list(c.co_lines()), list(c.co_positions()))
    print([c is d for d in seen], [c == d for d in seen], [hash(c) == hash(d) for d in seen])
    seen.append(c)
    try: exec(c)
    except AssertionError as e: print([(t.filename, t.name, t.lineno) for t in traceback.extract_tb(e.__traceback__)][1:])
c, d = empty("a.py", "f", 1), empty("a.py", "f", 1)
r = weakref.ref(c); del c; print(r() is None)
print(d.replace(co_name="z").co_name, d.co_name, empty("a.py", "f", 1).co_name)
for i in range(3000): empty("a.py", "f", i)
print(empty("a.py", "f", 5).co_firstlineno, empty("a.py", "f", 2999).co_firstlineno)
dis.dis(d)
