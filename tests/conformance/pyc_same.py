# a module that comes from its .pyc file does what it did when it was compiled: the lines that finalizers see, `async for` in a generator, sets of constants
import os, subprocess, sys, tempfile, textwrap
PROGRAMS = {"lines": """
    import sys
    class D:
        def __init__(s, n): s.n = n
        def __del__(s): print(s.n, sys._getframe(1).f_lineno, end="; ")
    x = D("a")
    x = 1
    y = 2
    x = D("b")
    del x
    x = [D("c")]
    x.clear()
    if y:
        x = D("d")
        x = 3
    def f():
        x = D("e")
        x = 1
        y = 2
        for x in D("f"), 2:
            pass
        return y
    f()
    class C:
        x = D("g")
        x = 1
        y = 2
    D("h")
    z = 7
    print()
""", "agen": """
    import asyncio
    class A:
        n = 0
        def __aiter__(self): return self
        async def __anext__(self):
            self.n += 1
            if self.n > 2: raise StopAsyncIteration
            return self.n
    async def g():
        async for x in A(): yield x
    async def main(): print([x async for x in g()], [x async for x in A() if x > 1])
    asyncio.run(main())
""", "error": """
    def f(x):
        try:
            return 1 / x
        finally:
            x = None
    import traceback
    try: f(0)
    except ZeroDivisionError: print(traceback.format_exc().replace(__file__, "FILE"))
"""}
with tempfile.TemporaryDirectory() as d:
    env = os.environ | {"LEANPYTHON_CACHE": ""}
    env.pop("PYTHONDONTWRITEBYTECODE", None)
    for n, s in PROGRAMS.items():
        with open(f"{d}/pyc_{n}.py", "w") as f: f.write(textwrap.dedent(s))
        for k in range(2):
            r = subprocess.run([sys.executable, "-c", f"import pyc_{n}"], cwd=d, env=env, capture_output=True, text=True)
            print(n, k, r.returncode, r.stdout.strip(), r.stderr)
        print(len(os.listdir(f"{d}/__pycache__")))
