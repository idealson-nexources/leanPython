# A dict where the ':' is missing after a key: the message comes from the first pass of the parser.
for m in ("single","exec","eval"):
  for s in ("values = {x:1, y:2, z w:3}","{x:1, y:2, z w:3}","{z w:3}","{x:1, z w}","{x:1, z w, 3}","{x:1, z}","{x:1, z 1}","{x:1, z w:3, 4}","[a b]","{a b}","{x:1, f() w:3}","{x:1, z w:3","(x, {y:1, z w:2})","{x:1,\n z w:3}\n", "{**a, b c:1}","{x:1 y:2}", "{x:1, y z}"):
    try: compile(s, "f", m); print("ok")
    except SyntaxError as e: print(m, repr(s), e.msg, e.args[1][1:])
