# Lookaheads, atomic groups and possessive repeats in patterns without a group, with a choice still to try: once written to stderr by the matcher
import os, re, tempfile
old = os.dup(2)
with tempfile.TemporaryFile() as f:
    os.dup2(f.fileno(), 2)
    for p in ("(?>)b|", "(?>a)c|ab", "(?=a)b|a", "(?:a|ab)(?=c)d|", "x*(?=y)z|xx", "a?(?>b)c|a", "(?:a|b)*(?=c)d|b", "(?:ab?)++c|.", "(?>a|b)*+c|ba", "(?!b)a(?=b)c|a", "(?<=a)b(?>c)d|b", "(a)|(?=b)c|b"):
        r = re.compile(p)
        print(p, [[m and m.span() for m in (r.search(s), r.match(s), r.fullmatch(s))] + r.findall(s) for s in ("", "ab", "abc", "xxy", "baab")])
    os.dup2(old, 2); f.seek(0); print(f.read())
