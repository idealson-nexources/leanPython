# One object for the same key in one text, wherever it is and however it is written; rows whose keys change in order, number or text.
import json
def ids(t, **k):
    seen = {}
    def go(v):
        if isinstance(v, dict):
            for a, b in v.items(): seen.setdefault(a, set()).add(id(a)); go(b)
        elif isinstance(v, list):
            for b in v: go(b)
    v = json.loads(t, **k); go(v)
    return v, sorted((a, len(s)) for a, s in seen.items())
rows = ['[{"aa": 1, "bb": 2}, {"aa": 3, "bb": 4}]', '[{"aa": 1, "bb": 2}, {"bb": 3, "aa": 4}, {"aa": 5}, {"bb": 6}]',
        '[{"a": 1, "ab": 2, "abc": 3}, {"ab": 1, "a": 2, "abcd": 3, "abc": 4}]', '[{"a\\u0062": 1}, {"ab": 2}, {"\\u0061b": 3}]',
        '{"k": {"k": {"k": {}}, "l": [{"k": 1, "l": 2}]}, "l": 0}', '[{"": 1}, {"": 2}, {"\\"": 3}, {"\\"": 4}, {"\\\\": 5}]',
        '[{"é": 1, "日本": 2}, {"é": 3, "日本": 4}, {"\\u00e9": 5}]', '[{"a" : 1 ,"b"\n:2}, {"a"\t:3,"b" :4}]', '[{"a": 1, "a": 2}, {"a": 3, "a": 4}]',
        '[{"x": "x", "y": "y"}, {"x": "y", "y": "x"}]', '[{}, {"a": {}}, {}, {"a": {"a": {}}}]']
for t in rows: print(ids(t)); print(ids(t.encode())[0] == json.loads(t))
for t in rows:
    print(json.loads(t, object_pairs_hook=lambda p: tuple(p)))
    print(json.loads(t, object_hook=lambda d: list(d)))
for t in ('[{"a": 1}, {"a" 1}]', '[{"a": 1}, {"a', '[{"a": 1}, {"a"', '[{"a": 1}, {"a":', '[{"a": 1}, {"a": 1,}]', '[{"a": 1}, {a: 1}]', '[{"a\n": 1}]', '[{"ab": 1}, {"ab\\x": 1}]'):
    try: print(json.loads(t))
    except json.JSONDecodeError as e: print(e)
