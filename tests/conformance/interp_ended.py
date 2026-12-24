# what one interpreter made and another one, while it runs, finds to be garbage: nobody meets it again
import _xxsubinterpreters as interps
import gc

first, second = interps.create(), interps.create()
names = "[c.__name__ for c in object.__subclasses__() + Exception.__subclasses__() if c.__name__.startswith('Of')]"
interps.run_string(first, "class OfFirst: pass\nclass OfFirstToo(Exception): pass")
interps.run_string(second, "class OfSecond: pass")
class OfMain: pass

for turn in range(30):
    # classes and code, in cycles that this interpreter leaves behind
    interps.run_string(first, f"""if 1:
        class Gone: pass
        class GoneToo(Exception): pass
        def f(a): return [a, {turn}, "of first"]
        f.me = f; f.__code__.co_code
        if {turn} == 3: print(f(1), flush=True)
        del f, Gone, GoneToo
    """)
    if turn % 2: gc.collect()
    else: interps.run_string(second, "import gc; gc.collect()")
    # the same code, asked for where it was not made
    def f(a): return [a, 3, "of first"]
    f.__code__.co_code
    f = type(f)(f.__code__.replace(co_name="g"), globals())
    if turn % 10 == 0:
        print(eval(names), f(turn), f.__name__, flush=True)
        for i in first, second: interps.run_string(i, f"print({names}, flush=True)")
interps.destroy(first)
interps.destroy(second)
gc.collect()
print(eval(names))
