import asyncio, warnings
def t(name, f):
    try: r = f()
    except BaseException as e: r = type(e).__name__ + ": " + str(e)
    print(name, r)
def syn(s):
    try: compile(s, "<x>", "exec"); return "ok"
    except SyntaxError as e: return f"{e.msg} {e.lineno} {e.offset} {e.end_lineno} {e.end_offset}"
for s in ("a[b:=0:1:2]", "a[b:=0]", "a[b:=0, 1:2]", "a[1:(b:=0):2]", "a[1:b:=0]", "a[b:=0:1]", "a[::b:=1]", "for (not 1) in []: pass", "(not 1) = 2", "not 1 = 2", "for not 1 in []: pass", "for (a < b) in []: pass", "[x for (not 1) in y]", "with a as (not 1): pass", "del (not 1)", "(not 1) += 1", "u'''\\N{}'''", "'\\N{'", "'\\N'", "'\\N{x'", "'ab\\N{}c'", "b'\\N{}'", "'\\N{nope}'", "f'\\N{}'", "f'\\N{nope}'"): print(repr(s), syn(s))
from typing import NamedTuple, Generic, TypeVar
T = TypeVar("T")
t("nt", lambda: type(NamedTuple)("x", (NamedTuple, NamedTuple), {}))
def f1(): 
    class X(NamedTuple, NamedTuple): x: int
def f2():
    class X(int, int): pass
def f3():
    class A: pass
    class X(A, object, A): pass
def f4():
    class X(object, int): pass
def f5():
    class X(Generic[T], Generic[T]): pass
def f6():
    class X(NamedTuple, Generic[T], Generic[T]): x: T
def f7(): return type("X", (list, list), {})
for f in f1, f2, f3, f4, f5, f6, f7: t(f.__name__, f)
def syn(s):
    try: compile(s, "<x>", "exec"); return "ok"
    except SyntaxError as e: return f"{e.msg} {e.lineno} {e.offset} {e.end_lineno} {e.end_offset} {e.text!r}"
for s in ("f'\\x'", "f'a{1}\\x'", "f'\\x{1}'", "f'\\x{1}b' 'c'", "'c' f'\\u12{1}'", "f'''\n\\x{1}\n'''", "f'{f\"\\x\"}'", "x = (1,\n f'\\U{1}')", "'a' '\\x' 'b'", "f'\\x' + 1", "fr'\\x' f'\\x'"): print(repr(s), syn(s))
