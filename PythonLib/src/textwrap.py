"""Text wrapping and filling."""
import re as _re


class TextWrapper:
    def __init__(self, width=70, initial_indent="", subsequent_indent="", expand_tabs=True, replace_whitespace=True, fix_sentence_endings=False,
                 break_long_words=True, drop_whitespace=True, break_on_hyphens=True, tabsize=8, *, max_lines=None, placeholder=" [...]"):
        self.width, self.initial_indent, self.subsequent_indent = width, initial_indent, subsequent_indent
        self.expand_tabs, self.replace_whitespace, self.tabsize = expand_tabs, replace_whitespace, tabsize
        self.break_long_words, self.drop_whitespace, self.break_on_hyphens = break_long_words, drop_whitespace, break_on_hyphens
        self.max_lines, self.placeholder = max_lines, placeholder

    def _chunks(self, text):
        if self.expand_tabs:
            text = text.expandtabs(self.tabsize)
        if self.replace_whitespace:
            text = _re.sub(r"[\t\n\x0b\x0c\r ]", " ", text)
        pat = r"(\s+|[^\s\w]*\w+[^0-9\W]-(?=\w+[^0-9\W]))" if self.break_on_hyphens else r"(\s+)"
        return [c for c in _re.split(pat, text) if c]

    def wrap(self, text):
        if self.width <= 0:
            raise ValueError(f"invalid width {self.width!r} (must be > 0)")
        chunks = self._chunks(text)[::-1]
        lines = []
        while chunks:
            indent = self.subsequent_indent if lines else self.initial_indent
            width = self.width - len(indent)
            cur, n = [], 0
            if self.drop_whitespace and chunks[-1].strip() == "" and lines:
                chunks.pop()
            while chunks and n + len(chunks[-1]) <= width:
                n += len(chunks[-1])
                cur.append(chunks.pop())
            if chunks and len(chunks[-1]) > width:
                left = max(width - n, 1 if width < 1 else 0)
                if self.break_long_words:
                    if left:
                        cur.append(chunks[-1][:left])
                        chunks[-1] = chunks[-1][left:]
                elif not cur:
                    cur.append(chunks.pop())
                n = sum(map(len, cur))
            if self.drop_whitespace and cur and cur[-1].strip() == "":
                n -= len(cur[-1])
                cur.pop()
            if cur:
                if self.max_lines is None or len(lines) + 1 < self.max_lines or (
                        (not chunks or self.drop_whitespace and len(chunks) == 1 and not chunks[0].strip()) and n <= width):
                    lines.append(indent + "".join(cur))
                else:
                    while cur:
                        if cur[-1].strip() and n + len(self.placeholder) <= width:
                            cur.append(self.placeholder)
                            lines.append(indent + "".join(cur))
                            break
                        n -= len(cur[-1])
                        cur.pop()
                    else:
                        if lines:
                            prev = lines[-1].rstrip()
                            if len(prev) + len(self.placeholder) <= self.width:
                                lines[-1] = prev + self.placeholder
                                break
                        lines.append(indent + self.placeholder.lstrip())
                    break
        return lines

    def fill(self, text):
        return "\n".join(self.wrap(text))


def wrap(text, width=70, **kw):
    return TextWrapper(width=width, **kw).wrap(text)


def fill(text, width=70, **kw):
    return TextWrapper(width=width, **kw).fill(text)


def shorten(text, width, **kw):
    return TextWrapper(width=width, max_lines=1, **kw).fill(" ".join(text.strip().split()))


def dedent(text):
    lines = [l if l.strip() else "\n" if l.endswith("\n") else "" for l in text.splitlines(keepends=True)]
    margin = None
    for l in lines:
        if not l.strip():
            continue
        ind = l[:len(l) - len(l.lstrip(" \t"))]
        if margin is None or margin.startswith(ind):
            margin = ind
        elif not ind.startswith(margin):
            i = 0
            while i < min(len(margin), len(ind)) and margin[i] == ind[i]:
                i += 1
            margin = margin[:i]
    if margin:
        lines = [l[len(margin):] if l.strip() else l for l in lines]
    return "".join(lines)


def indent(text, prefix, predicate=None):
    predicate = predicate or (lambda l: l.strip())
    return "".join(prefix + l if predicate(l) else l for l in text.splitlines(True))
