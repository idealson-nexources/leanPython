"""Refuse writes into Lean objects that the cyclic garbage collector would not hear of.

    python3 tests/writes.py

The collector (LeanPython/VM/Gc.lean) relies on being told when a cell refers to something else than before: `Cell.set` marks it. A piece
of C that writes into a Lean object by itself is accepted if it marks the cell too, if the object is one that it has just made, or if a line
above the function says why nothing has to be marked: `-- writes: why` (it changes no reference, what is written is never anchored…).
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
        if targets and not re.search(MARKS, code) and not any(line.lstrip().startswith(NOTE) for line in above):
            bad += 1
            line = text.count("\n", 0, m.start()) + 1
            name = re.search(r"opaque (\S+)", text[m.end():])
            print(f"{path.relative_to(root.parent)}:{line}: {name[1] if name else '?'} writes into {', '.join(sorted(targets))}")
if bad:
    print(f"{bad} writes that nothing explains: see {pathlib.Path(__file__).name}")
sys.exit(bad != 0)
