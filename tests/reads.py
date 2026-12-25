"""Refuse reads of memory, and new references, that Lean makes although the condition before them does not hold.

    python3 tests/reads.py

In `a && (← peek p)` and `a || (← peek p)` the read comes first, whatever `a` is. Write `if`s, or `andAlso`
(LeanPython/VM/Capi/Core.lean). Where the read is right in both cases, end the line with `-- read anyway: why`.
In the rest of the interpreter, the same for calls that may run code of the program: `onlyIf` (LeanPython/VM/Obj.lean).
In `a.size < 2 || (← f a[1]!)` the item is read too: a panic of Lean on stderr where the array is short, though the result is right.
In `f (← if a then pure x else return y)` the `return` does not give `y` to `f`, it leaves the whole function: write `pure`, or `-- leaves: why`.
Fields of types and the words before a block (`wordAt`…) can always be read, but for a pointer that the line compares with 0.
"""
import pathlib
import re
import sys

READS = r"peek\d*|rd\d*|cstr|strlen|getBytes|readStr|fromC|tyOf|flagsOf|tyHas|isNative|isText|isCapsule|hasFlag|sameName|sameItems|call\w*|clsOf|modOf|same|get|size"
# these make a reference, which stays if the condition does not hold
READS += r"|toC|ownV|borrow|incRef|newBlock|blockFor|tup"
# these may run code of the program: looked for in the whole interpreter; use `onlyIf` (Obj.lean)
CODE = r"eqv|sub|subset|truthy|tryAttr|getattr|attr|pyLen|call|callKw|callMeth|callFound|strV|reprV|hashV|next\?|toArr|getIter|iterOpt"
WHOLE = r"\(← (?:tyHas|isNative|flagsOf|get|same|peek|alone \(← peek) \(*(?:(?:wordAt|extraAt|workAt|keyAt) )?(\w+)(?: \+ (?:Off\.)?ty\.|\)| (?:\(?f[A-Z]|ty\.|\w+\)))"
MARK = "-- read anyway: "
LEAVES = "-- leaves: "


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
MEMORY = {*(root / "Capi").glob("*.lean"), root / "Ffi.lean", root / "Gc.lean"}
for path in sorted(root.rglob("*.lean")):
    names = f"{READS}|{CODE}" if path in MEMORY else CODE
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
            item = re.search(r"\.size\b", text[:m.start()]) and re.search(r"\(← [^|&]*\]!", right)
            if item or re.search(rf"\(← (?:\(← )?(?:{names}) ", right + " "):
                bad += 1
                print(f"{path.relative_to(root.parent.parent)}:{i + 1}: {line.strip()}")
                break
if bad:
    print(f"{bad} reads that no condition prevents: see {pathlib.Path(__file__).name}")
left = 0
for path in sorted(root.rglob("*.lean")):
    lines = path.read_text().splitlines()
    for i, line in enumerate(lines):
        if LEAVES in line or line.lstrip().startswith(("--", "/--")):
            continue
        for m in re.finditer(r"\(← *(?:if|match)\b", line):
            # what stands between parentheses of its own is another block, or a value
            inside, depth = "", 0
            for c in line[m.end():]:
                depth += (c in "([") - (c in ")]")
                if depth < 0:
                    break
                if depth == 0:
                    inside += c
            if re.search(r"\breturn\b", inside):
                left += 1
                print(f"{path.relative_to(root.parent.parent)}:{i + 1}: {line.strip()}")
                break
if left:
    print(f"{left} times `return` where a value is wanted: see {pathlib.Path(__file__).name}")
sys.exit(bad + left != 0)
