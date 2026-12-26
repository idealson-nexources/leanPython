# where a wrong escape is, for a warning and for the error that is made of it
import warnings
warnings.simplefilter("error")
for t in [r"f'\8{1}'", r"f'\d'", r"f'ab\d' + 5", r"f'{1}\d'", r"f'{1}\d{2} e' + 7", r"b'ab\d'", r"rb'\d'", r"u'\d'", r"  x + b'''a\d'''", r"'a' '\d'", r"'a' b'\d'", "b'a\\\n \\d'", r"f'''\d'''", r"f'{1:\d}'", r"f'{f'\d'}'", r"f'\{1}'", r"f'\d' 'x'", r"(f'\d',\n 3)", r"f'{1}' '\d'", r"f'{1}\400'", r"f'aa' f'\d{2}'"]:
    try: compile(t.strip(), "f", "exec"); print("none", t)
    except SyntaxError as e: print(e.msg, e.lineno, e.offset, e.end_lineno, e.end_offset, repr(e.text))
import warnings
def lines(t):
    with warnings.catch_warnings(record=True) as w:
        warnings.simplefilter("always")
        try: compile(t, "f", "exec")
        except SyntaxError as e: print(e.msg, end=" ")
    print([(str(x.message), x.lineno) for x in w])
for t in ["f'''a\n\\d\n'''", "f'''a\n\\d{1}\n\n\\e'''", "f'\\d{{\\e'", "f'\\d\\e'", "f'{{\\d'", "f'\\d}}\\e{2}\\8'", "f'{f'\\a\\d'}\\e'", "f'''\n{1:\\d}\n\\e'''", "f'\\{1}\\d'", "f'\\{{'", "f'\\}}'", "f'\\d{'", "f'\\d{1!x}'", "x = b'''\n\\d\n'''", "x = '''\n\\d\n\\e'''", "f'\\d' '\\e'", "'\\e' f'\\d{1}' '\\c'", "f'\\d{x!}'", "'\\d' + ", "f'\\é'"]: lines(t)
for t in "0x1for x in y", "1if 1else 2", "1or 2", "0b1and 3", "1.5in x":
    try: print(lines(t)); warnings.simplefilter("error"); compile(t, "f", "exec")
    except SyntaxError as e: print(e.msg, e.lineno, e.offset, e.end_lineno, e.end_offset, repr(e.text))
