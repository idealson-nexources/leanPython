"""Refuse writes into Lean objects that the cyclic garbage collector would not hear of.

    python3 tests/writes.py

The collector (LeanPython/VM/Gc.lean) relies on being told when a cell refers to something else than before: `Cell.set` marks it. A piece
of C that writes into a Lean object by itself is accepted if it marks the cell too, if the object is one that it has just made, or if a line
above the function says why nothing has to be marked: `-- writes: why` (it changes no reference, what is written is never anchored…).
Each must be named in the comment at the top of Gc.lean, which says what it reads and writes.
Not seen: what is written by address (`wr` in Gc.lean, `poke` and its like), and by C code in extension modules.
"""
import pathlib
import re
import sys

NOTE = "-- writes: "
# what is written into, as an expression of C
WRITES = [
    r"lean_ctor_set\w*\((\w+|#\d+|\([^,]*\)),",
    r"(\w+|\([^=;{}]*?\))->m_value\s*=(?!=)",
    r"lean_to_(?:array|sarray|string|external)\(([^()]+)\)->m_\w+(?:\[[^\]]*\])?\s*=(?!=)",
    r"(\w+)->m_(?:tag|objs\[[^\]]*\]|data\[[^\]]*\])\s*=(?!=)",
    r"lean_array_cptr\(([^()]+)\)\[[^\]]*\]\s*=(?!=)",
    r"lean_array_(?:set|uset|fset)\w*\((\w+|#\d+),",
]
MARKS = r"m_other & 8\) (?:\w+|\([^;]*\))->m_other \^= 24"


def fresh(code, name):
    """Is it an object that this code makes?"""
    return re.search(rf"\b{re.escape(name)}\s*=\s*lean_(?:alloc|mk)_\w+\(", code) is not None and not re.search(rf"\b{re.escape(name)}\s*=\s*(?:\(lean\w*\*\))?#", code)


root = pathlib.Path(__file__).resolve().parent.parent / "LeanPython"
named = set(re.findall(r"`(\w+)`", (root / "VM" / "Gc.lean").read_text().split("-/")[0]))
bad = 0
for path in sorted(root.rglob("*.lean")):
    text = path.read_text()
    for m in re.finditer(r'extern c inline "((?:[^"\\]|\\.)*)"', text, re.S):
        code = re.sub(r"\\\s*\n\s*", "", m[1])
        targets = {t[1] for w in WRITES for t in re.finditer(w, code)}
        # items written through a pointer to those of an array
        for p in re.finditer(r"lean_object\*\* (\w+) = lean_array_cptr\((\w+|#\d+)\)", code):
            if re.search(rf"\b{p[1]}\[[^\]]*\]\s*=(?!=)|mem(?:move|cpy)\({p[1]}\b", code):
                targets.add(p[2])
        targets = [t for t in targets if not fresh(code, t)]
        above = text[:m.start()].splitlines()[-6:]
        name = re.search(r"opaque (\S+)", text[m.end():])
        line = text.count("\n", 0, m.start()) + 1
        # besides, marks in headers and sizes of arrays
        if (targets or re.search(r"m_other = |->m_size \+?= ", code) and not re.search(r"lean_alloc_\w+\(", code)) and name and name[1] not in named:
            bad += 1
            print(f"{path.relative_to(root.parent)}:{line}: {name[1]} is not in the list of Gc.lean")
        if targets and not re.search(MARKS, code) and not any(line.lstrip().startswith(NOTE) for line in above):
            bad += 1
            print(f"{path.relative_to(root.parent)}:{line}: {name[1] if name else '?'} writes into {', '.join(sorted(targets))}")
if bad:
    print(f"{bad} writes that nothing explains: see {pathlib.Path(__file__).name}")
sys.exit(bad != 0)
