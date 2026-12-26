from wide import look, make

class Text(str): pass

edges = [0, 1, 0x7f, 0x80, 0xbf, 0xc0, 0xff, 0x100, 0x7ff, 0x800, 0xd7ff, 0xd800, 0xdbff, 0xdc00, 0xdfff, 0xe000, 0xffff, 0x10000, 0x3ffff, 0x40000, 0x10ffff]
texts = ["", "a", "é", "aé", "éa", "\x80", "ÿ", "Ā", "déjà vu", "日本", "a日", "😀", "é日😀", "\ud800", "a\udfffb", "é\udc80", "\ud83d\ude00", "x\0é\0", "\0", "é" * 300 + "日" * 300 + "😀" * 300]
texts += [chr(c) for c in edges] + ["é" + chr(c) + "z" for c in edges]
for s in texts:
    for t in s, Text(s):
        kind, ascii, n, chars = look(t)
        print(t.encode("unicode-escape")[:60], kind, ascii, n, chars[:12], sum(chars), chars[-1], chars[:-1] == [ord(c) for c in t])
for c in edges:
    for chars in [c], [c, 0x61, c], [0x61] * 9 + [c]:
        s = make(chars, max(chars))
        print(hex(c), len(s), s == "".join(map(chr, chars)), [ord(x) for x in s] == chars, hash(s) == hash("".join(map(chr, chars))), look(s)[0], s.encode("utf-8", "surrogatepass"))
