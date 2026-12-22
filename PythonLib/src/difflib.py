"""Comparing sequences."""
import collections
import re

Match = collections.namedtuple("Match", "a b size")


class SequenceMatcher:
    def __init__(self, isjunk=None, a="", b="", autojunk=True):
        self.isjunk, self.autojunk, self.a, self.b = isjunk, autojunk, None, None
        self.set_seqs(a, b)

    def set_seqs(self, a, b):
        self.set_seq1(a)
        self.set_seq2(b)

    def set_seq1(self, a):
        self.a, self.matching_blocks, self.opcodes = a, None, None

    def set_seq2(self, b):
        self.b, self.matching_blocks, self.opcodes = b, None, None
        self.b2j = {}
        for i, x in enumerate(b):
            self.b2j.setdefault(x, []).append(i)
        self.bjunk, self.bpopular = set(), set()
        if self.isjunk:
            self.bjunk = {x for x in self.b2j if self.isjunk(x)}
        n = len(b)
        if self.autojunk and n >= 200:
            self.bpopular = {x for x, ix in self.b2j.items() if x not in self.bjunk and len(ix) > n // 100 + 1}
        for x in self.bjunk | self.bpopular:
            del self.b2j[x]

    def find_longest_match(self, alo=0, ahi=None, blo=0, bhi=None):
        a, b, b2j, junk = self.a, self.b, self.b2j, self.bjunk
        ahi = len(a) if ahi is None else ahi
        bhi = len(b) if bhi is None else bhi
        bi, bj, size, lens = alo, blo, 0, {}
        for i in range(alo, ahi):
            new = {}
            for j in b2j.get(a[i], ()):
                if j < blo:
                    continue
                if j >= bhi:
                    break
                k = new[j] = lens.get(j - 1, 0) + 1
                if k > size:
                    bi, bj, size = i - k + 1, j - k + 1, k
            lens = new
        for pred in (lambda x: x not in junk), (lambda x: x in junk):
            while bi > alo and bj > blo and pred(b[bj - 1]) and a[bi - 1] == b[bj - 1]:
                bi, bj, size = bi - 1, bj - 1, size + 1
            while bi + size < ahi and bj + size < bhi and pred(b[bj + size]) and a[bi + size] == b[bj + size]:
                size += 1
        return Match(bi, bj, size)

    def get_matching_blocks(self):
        if self.matching_blocks is None:
            todo, found = [(0, len(self.a), 0, len(self.b))], []
            while todo:
                alo, ahi, blo, bhi = todo.pop()
                m = i, j, k = self.find_longest_match(alo, ahi, blo, bhi)
                if k:
                    found.append(m)
                    if alo < i and blo < j:
                        todo.append((alo, i, blo, j))
                    if i + k < ahi and j + k < bhi:
                        todo.append((i + k, ahi, j + k, bhi))
            out = []
            for i, j, k in sorted(found):
                if out and out[-1][0] + out[-1][2] == i and out[-1][1] + out[-1][2] == j:
                    out[-1][2] += k
                else:
                    out.append([i, j, k])
            self.matching_blocks = [Match(*x) for x in out] + [Match(len(self.a), len(self.b), 0)]
        return self.matching_blocks

    def get_opcodes(self):
        if self.opcodes is None:
            i = j = 0
            self.opcodes = r = []
            for ai, bj, n in self.get_matching_blocks():
                tag = "replace" if i < ai and j < bj else "delete" if i < ai else "insert" if j < bj else ""
                if tag:
                    r.append((tag, i, ai, j, bj))
                i, j = ai + n, bj + n
                if n:
                    r.append(("equal", ai, i, bj, j))
        return self.opcodes

    def get_grouped_opcodes(self, n=3):
        codes = list(self.get_opcodes()) or [("equal", 0, 1, 0, 1)]
        if codes[0][0] == "equal":
            t, i1, i2, j1, j2 = codes[0]
            codes[0] = t, max(i1, i2 - n), i2, max(j1, j2 - n), j2
        if codes[-1][0] == "equal":
            t, i1, i2, j1, j2 = codes[-1]
            codes[-1] = t, i1, min(i2, i1 + n), j1, min(j2, j1 + n)
        group = []
        for t, i1, i2, j1, j2 in codes:
            if t == "equal" and i2 - i1 > 2 * n:
                group.append((t, i1, min(i2, i1 + n), j1, min(j2, j1 + n)))
                yield group
                group = []
                i1, j1 = max(i1, i2 - n), max(j1, j2 - n)
            group.append((t, i1, i2, j1, j2))
        if group and not (len(group) == 1 and group[0][0] == "equal"):
            yield group

    def _r(self, m):
        n = len(self.a) + len(self.b)
        return 2.0 * m / n if n else 1.0

    def ratio(self):
        return self._r(sum(m[2] for m in self.get_matching_blocks()))

    def quick_ratio(self):
        have = collections.Counter(self.b)
        have.subtract(self.a)
        return self._r(len(self.b) - sum(v for v in have.values() if v > 0))

    def real_quick_ratio(self):
        return self._r(min(len(self.a), len(self.b)))


def get_close_matches(word, possibilities, n=3, cutoff=0.6):
    if not n > 0:
        raise ValueError(f"n must be > 0: {n!r}")
    if not 0.0 <= cutoff <= 1.0:
        raise ValueError(f"cutoff must be in [0.0, 1.0]: {cutoff!r}")
    r, s = [], SequenceMatcher()
    s.set_seq2(word)
    for x in possibilities:
        s.set_seq1(x)
        if s.real_quick_ratio() >= cutoff and s.quick_ratio() >= cutoff and s.ratio() >= cutoff:
            r.append((s.ratio(), x))
    return [x for _, x in sorted(r, reverse=True)[:n]]


def _range(a, b, ctx=False):
    n, start = b - a, a + 1
    if ctx:
        start -= not n
        return str(start) if n <= 1 else f"{start},{start + n - 1}"
    if n == 1:
        return str(start)
    return f"{start - (not n)},{n}"


def _header(marks, names, dates, end):
    return [f"{m} {f}{chr(9) + d if d else ''}{end}" for m, f, d in zip(marks, names, dates)]


def unified_diff(a, b, fromfile="", tofile="", fromfiledate="", tofiledate="", n=3, lineterm="\n"):
    started = False
    for g in SequenceMatcher(None, a, b).get_grouped_opcodes(n):
        if not started:
            started = True
            yield from _header(("---", "+++"), (fromfile, tofile), (fromfiledate, tofiledate), lineterm)
        yield f"@@ -{_range(g[0][1], g[-1][2])} +{_range(g[0][3], g[-1][4])} @@{lineterm}"
        for t, i1, i2, j1, j2 in g:
            if t == "equal":
                yield from (" " + x for x in a[i1:i2])
                continue
            if t in ("replace", "delete"):
                yield from ("-" + x for x in a[i1:i2])
            if t in ("replace", "insert"):
                yield from ("+" + x for x in b[j1:j2])


def context_diff(a, b, fromfile="", tofile="", fromfiledate="", tofiledate="", n=3, lineterm="\n"):
    pre = {"insert": "+ ", "delete": "- ", "replace": "! ", "equal": "  "}
    started = False
    for g in SequenceMatcher(None, a, b).get_grouped_opcodes(n):
        if not started:
            started = True
            yield from _header(("***", "---"), (fromfile, tofile), (fromfiledate, tofiledate), lineterm)
        yield "***************" + lineterm
        for marks, seq, skip, k in (("***", "****"), a, "insert", 1), (("---", "----"), b, "delete", 3):
            yield f"{marks[0]} {_range(g[0][k], g[-1][k + 1], True)} {marks[1]}{lineterm}"
            if any(t in ("replace", "insert" if skip == "delete" else "delete") for t, *_ in g):
                for op in g:
                    if op[0] != skip:
                        yield from (pre[op[0]] + x for x in seq[op[k]:op[k + 1]])


def IS_LINE_JUNK(line, pat=re.compile(r"\s*(?:#\s*)?$").match):
    return pat(line) is not None


def IS_CHARACTER_JUNK(ch, ws=" \t"):
    return ch in ws


class Differ:
    def __init__(self, linejunk=None, charjunk=None):
        self.linejunk, self.charjunk = linejunk, charjunk

    def compare(self, a, b):
        for t, alo, ahi, blo, bhi in SequenceMatcher(self.linejunk, a, b).get_opcodes():
            if t == "replace":
                yield from self._replace(a, alo, ahi, b, blo, bhi)
            elif t == "delete":
                yield from self._dump("-", a, alo, ahi)
            elif t == "insert":
                yield from self._dump("+", b, blo, bhi)
            else:
                yield from self._dump(" ", a, alo, ahi)

    def _dump(self, tag, x, lo, hi):
        for i in range(lo, hi):
            yield f"{tag} {x[i]}"

    def _plain(self, a, alo, ahi, b, blo, bhi):
        x, y = self._dump("-", a, alo, ahi), self._dump("+", b, blo, bhi)
        for g in (y, x) if bhi - blo < ahi - alo else (x, y):
            yield from g

    def _replace(self, a, alo, ahi, b, blo, bhi):
        """Pair up the two most similar lines, then recurse on both sides of them."""
        best, cutoff = 0.74, 0.75
        s = SequenceMatcher(self.charjunk)
        eqi = eqj = bi = bj = None
        for j in range(blo, bhi):
            s.set_seq2(b[j])
            for i in range(alo, ahi):
                if a[i] == b[j]:
                    if eqi is None:
                        eqi, eqj = i, j
                    continue
                s.set_seq1(a[i])
                if s.real_quick_ratio() > best and s.quick_ratio() > best and s.ratio() > best:
                    best, bi, bj = s.ratio(), i, j
        if best < cutoff:
            if eqi is None:
                yield from self._plain(a, alo, ahi, b, blo, bhi)
                return
            bi, bj, best = eqi, eqj, 1.0
        else:
            eqi = None
        yield from self._side(a, alo, bi, b, blo, bj)
        x, y = a[bi], b[bj]
        if eqi is None:
            s.set_seqs(x, y)
            p = q = ""
            for t, i1, i2, j1, j2 in s.get_opcodes():
                n, m = i2 - i1, j2 - j1
                c, d = {"replace": "^^", "delete": "-+", "insert": "-+", "equal": "  "}[t]
                p, q = p + c * n, q + d * m
            yield from self._marked(x, y, p, q)
        else:
            yield "  " + x
        yield from self._side(a, bi + 1, ahi, b, bj + 1, bhi)

    def _side(self, a, alo, ahi, b, blo, bhi):
        if alo < ahi and blo < bhi:
            yield from self._replace(a, alo, ahi, b, blo, bhi)
        elif alo < ahi:
            yield from self._dump("-", a, alo, ahi)
        else:
            yield from self._dump("+", b, blo, bhi)

    def _marked(self, x, y, p, q):
        def tags(line, t):
            return "".join(c if k == " " and c.isspace() else k for c, k in zip(line, t)).rstrip()
        p, q = tags(x, p), tags(y, q)
        yield "- " + x
        if p:
            yield f"? {p}\n"
        yield "+ " + y
        if q:
            yield f"? {q}\n"


def ndiff(a, b, linejunk=None, charjunk=IS_CHARACTER_JUNK):
    return Differ(linejunk, charjunk).compare(a, b)


def restore(delta, which):
    if int(which) not in (1, 2):
        raise ValueError(f"unknown delta choice (must be 1 or 2): {which!r}")
    for line in delta:
        if line[:2] in ("  ", "- " if int(which) == 1 else "+ "):
            yield line[2:]
