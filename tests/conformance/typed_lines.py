"""What a session says of wrong lines, and what the code keeps of the flags of `compile`."""
import __future__, codeop, subprocess, sys

def session(text):
    r = subprocess.run([sys.executable, "-E", "-q", "-i"], input=text, capture_output=True, text=True)
    print(repr(text), r.returncode)
    print(r.stdout, r.stderr, sep="--\n")

session('(1 +\nraise ValueError("last")\n2)\n"end"\n')
session('[1,\n2 3\n]\n')
session('f(\n  a b\n)\n')
session('{1: 2,\n  )\n')
session('(1 +\n')
session('x = (1,\n  2)\nx\n')
session('def f(:\n  pass\n\n1\n')
session('if 1:\n  a b\n\n1\n')
session('from __future__ import annotations\ndef f(a: b): pass\n\nf.__annotations__\n')
session('from __future__ import annotations\nclass A:\n  x: b\nA.__annotations__\n')
session('if 1:\n\n  2\n\n')
session('if 1:\n  2\n  \n  # c\n  3\n\n4\n')
session('try:\n  1\n\n5\n')
session('# c\n  # c\n\n1\n')
session('x = 1')
session('if 1: 2')
session("x = \'\'\'a\n\nb\'\'\'\nx\n")
session("\'\'\'a")
session('x \\')
session('(1,\\')
session(' ')
session('{1 2\n}\n')
session('(\n1 = 2\n)\n5\n')

# where the whole text is there, the parenthesis is told first
for text in ('(1 +\nraise ValueError("last")', '(1 +\nraise ValueError("last")\n2)'):
    for mode in ("exec", "single"):
        try: compile(text, "f", mode)
        except SyntaxError as e: print(e)

# at the end of the text
for text in ("x \\", "\\", "x \\ ", "  \\", "(1,\\"):
    for mode in ("exec", "eval"):
        try: compile(text, "f", mode)
        except SyntaxError as e: print(e.args)

for name in __future__.all_feature_names:
    flag = getattr(__future__, name).compiler_flag
    c = compile("def f(): return [x for x in y]\n", "f", "exec", flag)
    print(name, hex(flag), hex(c.co_flags), hex(c.co_consts[0].co_flags), hex(eval(compile("compile('1', 'f', 'eval').co_flags", "f", "eval", flag))),
          hex(eval(compile("compile('1', 'f', 'eval', dont_inherit=True).co_flags", "f", "eval", flag))))
c = compile("x", "f", "exec", __future__.division.compiler_flag | __future__.generator_stop.compiler_flag)
print(hex(c.co_flags), c == compile("x", "f", "exec"), hex(compile("from __future__ import division\nx", "f", "exec").co_flags))
import marshal
print(hex(marshal.loads(marshal.dumps(c)).co_flags), hex(c.replace(co_name="g").co_flags))
k = codeop.Compile()
k("from __future__ import annotations, division", "f", "single")
print(hex(k("x", "f", "single").co_flags), hex(k.flags))
