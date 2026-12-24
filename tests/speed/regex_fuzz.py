"""Random regular expressions on random texts, with this interpreter and CPython: every way of searching must give the same (for whoever changes Lib/Sre*.lean).

  regex_fuzz.py BIN [SEED [N]]           N patterns (3000), 4 texts and 10 searches each; prints the first differences. CPYTHON=… names the other interpreter (python3.12)
"""
import os, random, re, subprocess, sys

LETTERS = "aabbcAB1_ \n-éÉßµΣσς٣\u212aık"  # some change their case in unusual ways


class Maker:
    def __init__(self, r, asbytes): self.r, self.few, self.groups = r, asbytes, 0

    def letter(self): return re.escape(self.r.choice(LETTERS[:13] if self.few else LETTERS))

    def atom(self, d):
        R, k, alt = self.r, self.r.random(), lambda: self.alt(d - 1)
        if k < .38 or d <= 0: return self.letter()
        if k < .5: return R.choice([r"\w", r"\d", r"\s", ".", r"\W", r"\b", r"\B", "^", "$", r"\A", r"\Z", r"\S"])
        if k < .6: return "[" + R.choice(["", "", "^"]) + "".join(R.choice([self.letter(), self.letter(), r"\w", r"\d", r"\s", r"\W", "a-c", "A-Z", "0-9", r"\S"]) for _ in range(R.randint(1, 3))) + "]"
        if k < .72: self.groups += 1; return f"({alt()})"
        for limit, start in (.84, "(?:"), (.87, "(?="), (.90, "(?!"), (.94, "(?>"), (.96, None), (.98, "(?i:"):
            if k < limit and start: return f"{start}{alt()})"
        if k < .985: return f"(?<{R.choice('=!')}{self.letter()}{self.letter()})"
        if not self.groups: return self.letter()
        return f"\\{R.randint(1, self.groups)}" if k < .993 else f"(?({R.randint(1, self.groups)}){self.seq(d - 1)}|{self.seq(d - 1)})"

    def seq(self, d):
        out = ""
        for _ in range(self.r.randint(1, 4)):
            out += self.atom(d)
            if self.r.random() < .4: out += self.r.choice(["*", "+", "?", "{2}", "{1,2}", "{0,3}", "{2,}"]) + self.r.choice(["", "", "", "?", "+"])
        return out

    def alt(self, d): return "|".join(self.seq(d) for _ in range(self.r.choice([1, 1, 1, 2, 2, 3, 4])))


def show(m): return m and (m.span(), [m.span(i) for i in range(1, m.re.groups + 1)], m.lastindex)


def run(seed, n):
    import warnings; warnings.simplefilter("ignore"); R = random.Random(seed)
    for i in range(n):
        b = R.random() < .2; p = Maker(R, b).alt(R.randint(1, 3)); flags = R.choice([0, 0, 0, re.I, re.M, re.S, re.I | re.M, 0 if b else re.A, 0 if b else re.I | re.A])
        texts = ["".join(R.choice(LETTERS[:13] if b else LETTERS[:R.choice([13, 13, 15, len(LETTERS)])]) for _ in range(R.randint(0, 12))) for _ in range(4)]
        ends = [(R.randint(0, len(s)), R.randint(0, len(s) + 1)) for s in texts]
        try: r = re.compile(p.encode() if b else p, flags)
        except (re.error, OverflowError, RecursionError) as e: print(i, ascii(p), type(e).__name__, ascii(e)); continue
        for s, (x, y) in zip(texts, ends):
            if b: s = s.encode()
            found = [show(m) for m in (r.search(s), r.match(s), r.fullmatch(s), r.search(s, x), r.match(s, x, y), r.search(s, 0, y))]
            print(i, int(flags), ascii(p), ascii(s), x, y, found, [show(m) for m in r.finditer(s)], ascii((r.findall(s), r.split(s), r.sub(b"<>" if b else "<>", s))))


if __name__ == "__main__":
    if sys.argv[1:2] == ["--run"]: run(int(sys.argv[2]), int(sys.argv[3])); sys.exit()
    if not 2 <= len(sys.argv) <= 4: sys.exit(__doc__)
    from count import ENV, binary
    seed, n = (sys.argv[2:] + ["1", "3000"][len(sys.argv) - 2:])
    # a place outside an array would only be told on stderr
    a, b = (subprocess.run([binary(x), os.path.abspath(__file__), "--run", seed, n], env=ENV | {"LEAN_ABORT_ON_PANIC": "1"}, stdout=subprocess.PIPE, text=True).stdout.splitlines() for x in (os.environ.get("CPYTHON", "python3.12"), sys.argv[1]))
    bad = [(x, y) for x, y in zip(a, b) if x != y]; print(f"seed {seed}: {len(a)} lines of CPython, {len(b)} of the other, {len(bad)} differ")
    for x, y in bad[:5]: print("  CPython", x[:600]); print("  other  ", y[:600])
    sys.exit(bool(bad) or len(a) != len(b))
