"""What the replacement of PyYAML (`PythonLib/src/yaml`) reads and writes, compared with PyYAML itself: random data and random documents, many of them
wrong. `yaml_subset.out` is what CPython 3.12 prints with PyYAML 6.0.5 from PyPI: a digest of each result, or the result itself with `-v`.

The replacement may refuse what PyYAML accepts, but only with NotImplementedError: `tests/replacements.sh` counts these lines and compares all others."""
import datetime
import hashlib
import random
import sys
import yaml

R = random.Random(5)
verbose = "-v" in sys.argv
pick = lambda x: x[R.randrange(len(x))]


def result(f):
    try:
        r = repr(f())
    except yaml.YAMLError:
        return "YAMLError"
    except NotImplementedError as e:
        return f"not implemented: {e}"
    except Exception as e:  # PyYAML's own faults
        return type(e).__name__
    return r if verbose else hashlib.sha256(r.encode()).hexdigest()[:12]


WORDS = ["", " ", "a", "b c", "word " * 30, "x" * 90, "it's", 'say "x"', "a\\nb", "a\nb", "a\n", "\na", " a", "a ", "a  b", "\ta", "a\tb", "é", "\x07"] + """
1 -1 +5 0 00 08 -0 010 0o17 0x 0x1f 0b101 1_000 1__0 1.5 1. .5 1.e3 1e3 1e+3 1.5e3 1.0e+3 .inf -.inf +.inf .Inf .INF -.INF .nan .NaN
true True TRUE tRUE yes No off on y n Y N ~ null Null NULL nULL = << 1:30 1:30:20 12:30:45 192.168.0.1 2024-01-02 2024-1-2 2024-01-02T03:04:05Z
2024-01-02t03:04:05.5+01:00 - -x -- --- ... ? ?x : :x a: a:b a#b #c !x &a *a %x @x `x 'q' "q" a,b , [x {y x] y} [] {} [ ] { } | > ! & *
""".split() + ["2024-01-02 03:04:05", "a: b", "a #b", "- x", "? x", ": x", "k: [1, 2]", "1: 2"]
SCALARS = [0, 7, -12, 10**20, 1.5, 1e20, 1e-7, -0.0, float("inf"), 1e16, 123456.789, True, False, None, datetime.date(2024, 1, 2),
           datetime.datetime(2024, 1, 2, 3, 4, 5), datetime.datetime(2024, 1, 2, 3, 4, 5, 500000), b"abc"]


def data(depth):
    k = R.randrange(10)
    if depth == 0 or k < 5:
        return pick(WORDS) if k % 2 else pick(SCALARS)
    if k < 8:
        return [data(depth - 1) for _ in range(R.randrange(4))]
    return {pick(["a", "b", "c d", "1", 1, True, None, "x: y", "é", 1.5]): data(depth - 1) for _ in range(R.randrange(4))}


for i in range(400):
    v = data(3)
    for kw in {}, {"default_flow_style": True}, {"sort_keys": False, "allow_unicode": True, "explicit_start": bool(i % 2)}:
        print("dump", i, v if verbose else "", *kw, "=>", result(lambda: yaml.safe_dump(v, **kw)))

# lines about as long as PyYAML allows
for n in [*range(70, 86), *range(115, 131), 300]:
    for v in "x" * n, "x" * n + " y", "x" * n + " y z", "x" * n + "  y", "'" + "x" * n + " y", ["x" * n, 1], {"x" * n: 1}, {"x" * n: "y z"}, {"a": ["x" * n]}, {"a": {"b": "x" * n + " c"}}:
        for kw in {}, {"default_flow_style": True}:
            print("dump", n, v if verbose else "", *kw, "=>", result(lambda: yaml.safe_dump(v, **kw)))

DOCUMENT = """a: 1
b: [1, 2, {c: d}]
c:
  - x
  - y: 1
    z: 2
  -
    - q
  - - r
    - s
d: |
  text
   more

  end
e: >-
  folded
  text

  para
f: "a\\tb\\u00e9"
g: 'it''s'
h: &x {k: v}
i: *x
j:
  <<: *x
  l: 3
k: !!str 5
? l
: m
n: plain text
  over lines
o:   # comment
  p: null
"q r": 1
""".split("\n")
LINES = """- a|- b: 1|  c: 2|key: value|  - nested|- [a, b|  c]|{a: 1, b: 2}|{a, b: }|[a: 1, b]|# comment|---|...|%YAML 1.1||- 'a|  b'|- "a|  b"|- &a 1|- *a|- !!int '3'
- !!binary YQ==|- !foo x|- !!set {a, b}|- !!omap [a: 1]|a:|  b|b:|- c|- d|a: b: c|'x': y|? a|? [a, b]|: c|- - - 1|-|- |a : 1|a:  1  # c|a: 1#c|url: http://x:80/
time: 12:30:45|a: 'x' y|a: [1,2] z|[]: 1|''|a: *nope|a: &b|a: &b c|*b : 1|1: 2|true: 3|1.5: x|"a\\x41"|"\\q"|'|"|!!str|!!null ''|!!bool yes|!!seq [1]
key with spaces: v|--- a|--- # c|--- {a: 1}|a: 1 |   a: 1|   b: 2| - 1| - 2| x|   lit""".replace("\n", "|").split("|") + [
    "- |", "- >", "x: |2", "x: |+", "x: >+", "x: |-", "a: |", "a: >\n  x\n    y\n  z", "a: >\n\n  x\n\n\n  y\n", "a: |\n\n  x\n\n\n", "--- |\n x", "\tx", "a:\t1", "- \t1"]


def document():
    k = R.randrange(4)
    if k == 0:  # a part of a good one, with some errors
        lines = DOCUMENT[:]
        for _ in range(R.randrange(3)):
            j, what = R.randrange(len(lines)), R.randrange(4)
            if what == 0:
                del lines[j]
            elif what == 1:
                lines[j] = " " * R.randrange(4) + lines[j].lstrip()
            elif what == 2:
                lines.insert(j, pick(LINES))
            else:
                cut = R.randrange(len(lines[j]) + 1)
                lines[j] = lines[j][:cut] + pick("-:#,[]{}'\"&*!|> \n") + lines[j][cut:]
        first = R.randrange(len(lines))
        return "\n".join(lines[first:first + 1 + R.randrange(12)])
    if k == 1:
        return "\n".join([pick(LINES) for _ in range(1 + R.randrange(4))]) + pick(["", "\n"])
    if k == 2:
        return pick(["", "a: ", "- ", "[", "{a: ", "- - "]) + pick(WORDS) + pick(["", "\n", " # c", "]", "}"])
    return "\n".join([pick(["", "  ", "    "]) + pick(["a: ", "b:", "- ", "- c: ", "'d': ", "? ", ": "]) + pick(WORDS) for _ in range(1 + R.randrange(5))])


for i in range(3000):
    text = document()
    print("load", repr(text) if verbose else i, "=>", result(lambda: list(yaml.safe_load_all(text))))
