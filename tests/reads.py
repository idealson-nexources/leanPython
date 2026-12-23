"""Refuse reads of memory, and new references, that Lean makes although the condition before them does not hold.

    python3 tests/reads.py

In `a && (← peek p)` and `a || (← peek p)` the read comes first, whatever `a` is. Write `if`s, or `andAlso`
(LeanPython/VM/Capi/Core.lean). Where the read is right in both cases, end the line with `-- read anyway: why`.
Fields of types and the words before a block (`wordAt`…) can always be read, but for a pointer that the line compares with 0.
"""
import pathlib
import re
import sys

READS = r"peek\d*|rd\d*|cstr|strlen|getBytes|readStr|fromC|tyOf|flagsOf|tyHas|isNative|isText|isCapsule|hasFlag|sameName|sameItems|call\w*|clsOf|modOf|same|get|size"
# these make a reference, which stays if the condition does not hold
READS += r"|toC|ownV|borrow|incRef|newBlock|blockFor|tup"
WHOLE = r"\(← (?:tyHas|isNative|flagsOf|get|same|peek|alone \(← peek) \(*(?:(?:wordAt|extraAt|workAt|keyAt) )?(\w+)(?: \+ (?:Off\.)?ty\.|\)| (?:\(?f[A-Z]|ty\.|\w+\)))"
MARK = "-- read anyway: "


def after(text, start):
    """The rest of the condition from `start` on: to `then`, `do`… or the parenthesis that closes it."""
    depth = 0
    for m in re.compile(r"[()\[\]]|\b(?:then|else|do|let)\b|:=|;|<\||--").finditer(text, start):
        if m[0] in "([":
            depth += 1
        elif m[0] in ")]":
            depth -= 1
            if depth < 0:
                return text[start:m.start()]
        elif depth == 0:
            return text[start:m.start()]
    return text[start:]


root = pathlib.Path(__file__).resolve().parent.parent / "LeanPython" / "VM"
bad = 0
for path in sorted([*(root / "Capi").glob("*.lean"), root / "Ffi.lean", root / "Gc.lean"]):
    lines = path.read_text().splitlines()
    for i, line in enumerate(lines):
        if MARK in line or line.lstrip().startswith(("--", "/--")):
            continue
        # a condition may go on in the next line
        text = line + " " + lines[i + 1].strip() if line.rstrip().endswith(("&&", "||")) else line
        for m in re.finditer(r"&&(?!&)|(?<!\|)\|\|(?!\|)", text):
            if text[m.start() - 1] == "&":
                continue
            right = re.sub(WHOLE, lambda w: w[0] if re.search(rf"\b{w[1]} != 0", text[:m.start()]) else "", after(text, m.end()))
            if re.search(rf"\(← (?:\(← )?(?:{READS})\b", right):
                bad += 1
                print(f"{path.relative_to(root.parent.parent)}:{i + 1}: {line.strip()}")
                break
if bad:
    print(f"{bad} reads that no condition prevents: see {pathlib.Path(__file__).name}")
sys.exit(bad != 0)
