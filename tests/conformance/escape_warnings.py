# what the warnings about invalid escapes say
import warnings, codecs
warnings.simplefilter("always")
def show(f):
    with warnings.catch_warnings(record=True) as w:
        warnings.simplefilter("always")
        try: r = ascii(f())
        except Exception as e: r = type(e).__name__ + " " + str(e)
        print(r, [(str(x.message), x.category.__name__) for x in w])
for t in r"\8", r"\9", r"\80", r"a\80", r"\78", r"\377", r"\378", r"\400", r"\777", r"\4", r"\7a", r"\500", r"\d", r"\é", r"\399", r"\08", r"\ ", r"\8\d", r"\1000", r"\400\d":
    print(t)
    for q in "'%s'", "b'%s'", "f'%s{1}'", "f'{1}%s'", "'''\n%s'''", "f'{1:%s}'", "'x' '%s'":
        if "b" in q and "é" in t: continue
        show(lambda: eval(q % t))
    if "é" not in t: show(lambda: codecs.escape_decode(t.encode())); show(lambda: t.encode().decode("unicode_escape"))
with warnings.catch_warnings():
    warnings.simplefilter("error")
    for t in r"'\8'", r"b'\9'", r"'\400'", r"f'\8{1}'", r"'\d'":
        try: eval(t)
        except SyntaxError as e: print(e.msg, e.offset, e.end_offset, e.text)
# positions in the errors of escapes, after characters that are not ASCII
for s in r"'é\xq'", r"'é\N{zz}'", r"'\é\xq'", r"'é\u12'", r"'é\U00ffffff'", r"'aé€\N'", r"'é\N{}'", r"'é\N{'", r"b'a\xq'", r"f'é{1}é\xq'", r"f'aé\N{zz}'", "'é\n\\xq'", r"'\d\xq'", r"'\400é\xq'":
    try: print(ascii(eval(s)))
    except SyntaxError as e: print(e.msg, e.lineno, e.offset, e.end_offset)
