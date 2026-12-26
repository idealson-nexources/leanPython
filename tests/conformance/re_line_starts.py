# Patterns that begin with `^` under re.MULTILINE: matches are looked for at the beginning of lines only
import re, textwrap
texts = ["", "\n", "a", "\n\n", "a\n", "a\nb", "\na\n\nb\n", "  a\n\tb\n  \nc d", "\r\na\rb\n", "é\n  日\n\n😀 x\n", "x\n" * 5]
patterns = ["^", "(^)", "^a", "^[ \t]+", "^[ \t]+$", "(^[ \t]*)(?:[^ \t\n])", "((^)\\s*)\\w", "(?:^)b?", "^$", "^\\b", "\\b^", "(?:^a|b)", "(?=^).", "^\\n", "(?<=\\n)^", "^(?:x\\n)*", "(?s:^.*)", "$^", "^^b", "^.*?$"]
for p in patterns:
    r = re.compile(p, re.M)
    for t in texts:
        print(repr(p), ascii(t), [m.span() for m in r.finditer(t)], ascii(r.findall(t)), ascii(r.sub("<>", t)), ascii(r.split(t)), ascii(r.search(t)), ascii(r.match(t)))
        for i in range(len(t) + 2):
            for j in range(i, len(t) + 1):
                m = r.search(t, i, j)
                print(end=str(m and m.span()) + " ")
        print()
        b = t.encode()
        print([m.span() for m in re.compile(p.encode(), re.M).finditer(b)], end=" ")
        s = r.scanner(t, 1)
        while m := s.search(): print(m.span(), end="")
        print()
print(textwrap.dedent("   a\n     b\n  \n   é\n"))
