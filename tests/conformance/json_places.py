# `json` reads a text by its bytes, and names places by its characters: errors and ends in texts of one, two, three and four bytes a character.
import json
from json import decoder, scanner

FILL = ["", "a", "é", "日本", "😀x", "\ud800"]
BAD = ['', '"', '"a', '"\\', '"\\x"', '"\\é"', '"\\u"', '"\\u12"', '"\\u12"  ', '"\\u12é4"', '"\\uD83D\\u12"', '"\\uD83D\\u12é"', '"\\uD83D\\u"', '"\\uD83D\\u12é456"', '"\\uD83D\\u00e9"', '"\\uD83D\\uDE00"',
       '"\\uD83Dx"', '"\\uD83D"', '"\\uDE00\\uD83D"', '"\t"', '"\x00"', '"\\\x00"', '\x00', '[', '[1', '[1,', '[1,]', '[1 2]', '[,1]', '{', '{"a"', '{"a":', '{"a":1', '{"a":1,', '{"a":1,}', '{"a" 1}', '{"a":}',
       '{1:2}', "{'a':1}", '{"a":1 "b":2}', 'nul', 'nulL', 'null', 'tru', 'true', 'fals', 'false', 'Na', 'NaN', 'Infinit', 'Infinity', '-', '-Infinit', '-Infinity', '-a', '-0', '-0.0', '01', '0', '-01', '1.', '1.e5',
       '1e', '1e+', '1E5', '1e-3', '1.5e+3x', '.5', '+1', '1' * 18, '9' * 19, '-' + '8' * 40, '1' * 700, '1.7976931348623157e309', '[]', '{}', ' [ ] ', ' { } ', '[ 1 , 2 ]', '{ "a" : 1 , "b" : [ ] }',
       '\u00a01', '1\u00a0', '\ufeff1', '[1]]', '{"a":1,"a":2}', '"\\"\\\\\\/\\b\\f\\n\\r\\t"', '"a\\nb\\u00e9c"', '\u0663']


def show(f):
    try: r = f()
    except json.JSONDecodeError as e: return f"{e.msg} | {e.pos} {e.lineno} {e.colno}"
    except StopIteration as e: return f"stop {e.value}"
    except Exception as e: return f"{type(e).__name__}: {str(e)[:90]}"
    r = ascii(r)
    return r if len(r) < 120 else r[:60] + "..." + str(len(r))


for text in BAD:
    print(ascii(text)[:50])
    seen = None
    for fill in FILL:
        whole = '["' + fill + '",\n' + text
        r = show(lambda: json.loads(whole)), show(lambda: json.loads(text)), show(lambda: json.loads(text, strict=False))
        if r != seen: print("  ", ascii(fill), *r, sep=" ; ")
        seen = r

print("-- places")
scan = json.JSONDecoder().scan_once
for text in ["é[1]日", "日 {\"é\": \"😀\"} 😀", "abc", "\ud800\"\ud800\"\ud800", "7é", "é7"]:
    for i in list(range(len(text) + 2)) + [10 ** 30, -1]:
        print(ascii(text), i, show(lambda: scan(text, i)))
    for i in range(-1, len(text) + 2):
        print("  string", i, show(lambda: decoder.scanstring(text, i)), show(lambda: decoder.scanstring(text, i, False)))

print("-- many values in one text, there and back")
text = " ".join(json.dumps({"n": i, "é": "日" * (i % 5)}, ensure_ascii=False) for i in range(300))
d, i, places, out = json.JSONDecoder(), 0, [], []
while i < len(text):
    v, j = d.raw_decode(text, i); out.append(v); places.append(i); i = j + 1
print(len(out), sum(v["n"] for v in out), places[:5], places[-1], i)
print(all(d.raw_decode(text, p)[0] == v for p, v in reversed(list(zip(places, out)))))

print("-- hooks")
class Text(str): pass
print(json.loads(Text('{"a": [1.5, 2, NaN]}'), parse_float=lambda s: ("f", s), parse_int=lambda s: ("i", s), parse_constant=lambda s: ("c", s)))
print(json.loads('{"a": {"b": 1, "b": 2}, "c": {}}', object_pairs_hook=lambda p: p))
print(json.loads('{"a": {"b": 1, "b": 2}, "c": {}}', object_hook=lambda p: sorted(p.items())))
print(json.loads('[{"é": 1}, {"é": 2}]', object_hook=lambda p: json.loads('{"日": [%d]}' % p.get("é", 0)) if "é" in p else p))
def fail(p): raise KeyError("hook")
print(show(lambda: json.loads('[{"a": 1}]', object_hook=fail)))
print(show(lambda: json.loads("[" * 100000)), show(lambda: json.loads('{"a":' * 100000)))
print(show(lambda: scan(b"1", 0)), show(lambda: scan("1", "0")), show(lambda: scan("1")), show(lambda: decoder.scanstring(b"1", 0)), sep="\n")
a, b = json.loads('[{"key one": 1}, {"key one": 2}]')
print([*a][0] is [*b][0], list(a.items()), list(b.items()))
