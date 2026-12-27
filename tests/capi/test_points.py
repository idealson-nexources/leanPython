"""Lone surrogates, and the characters of a private plane that LeanPython writes in two parts (`VM/Points.lean`), seen and made by C."""
import points
import random

chars = ["a", "é", "\u0130", "\ud800", "\udc80", "\udfff", "\U000f1800", "\U0010f000", "\U0010f080", "\U0010f7ff", "\U0010f800", "\U0010f801", "\U0010ffff", " "]
R = random.Random(12)
texts = ["", *chars, *("".join(R.choices(chars, k=R.randint(2, 6))) for _ in range(120))]


def show(name, f, *a):
    try:
        r = f(*a)
    except Exception as e:
        r = e
    print(name, *map(ascii, a), ascii(r))
    return r


for s in texts:
    show("see", points.see, s)
    r = show("make", points.make, s)
    print([x == s and hash(x) == hash(s) and len(x) == len(s) for x in r[:7]])
    for x in r:
        show("see", points.see, x)
    show("codecs", points.codecs, s)
for s in texts:
    show("two", points.two, s, s[1:3])
    show("two", points.two, s, R.choice(texts))
    show("two", points.two, s, "".join(list(s)))
for c in [*chars, "", "ab", "\ud800a"]:
    show("one", points.one, c)
