"""Is every global cell known to be common to all interpreters, or to be one that each has of its own?

    python3 tests/cells.py

A cell that is forgotten would leak from one interpreter to another without a word. Those of each interpreter are in
LeanPython/VM/Lib/Interps.lean, the common ones, with the reason, in LeanPython/VM/interp_cells.txt.
"""
import pathlib
import re
import sys

root = pathlib.Path(__file__).resolve().parent.parent / "LeanPython" / "VM"
cells, functions = {}, set()
for path in sorted(root.rglob("*.lean")):
    spaces = []
    for number, line in enumerate(path.read_text().splitlines(), 1):
        if m := re.match(r"namespace (\S+)", line):
            spaces.append(m[1])
        elif (m := re.match(r"end (\S+)", line)) and spaces and spaces[-1].endswith(m[1]):
            spaces.pop()
        m = re.match(r"(?:@\[[^\]]*\] )?(?:private )?initialize ([\w.']+) *:(?!=) *(.*)", line)
        if not m:
            continue
        kind, _, start = m[2].partition("←")
        kind = kind.strip()
        if not (kind.startswith(("Cell", "IO.Ref")) or kind == "U" or re.match(r"\s*mk(Cell|Dict|List|Set|U)\b", start)):
            continue
        inside = re.sub(r"^(Cell|IO\.Ref) ", "", kind)
        name = ".".join([*spaces, m[1]]).removeprefix("LeanPython.VM.")
        # a function of Lean, or one with its pair
        if re.fullmatch(r"\(?(Option \()?[^×]*→.*", inside) or re.fullmatch(r"\((M|BaseIO)\b.*\)", inside) or "→ BaseIO" in inside:
            functions.add(name)
            continue
        cells[name] = f"{path.relative_to(root.parent.parent)}:{number}"

text = (root / "Lib" / "Interps.lean").read_text()
own = re.findall(r"erInterp ([\w.']+) ?(?=\S|$)", text, re.M)
own = [n for n in own if n != "u"]
for group in re.findall(r"for \w+ in \[(.*?)\]", text):
    own += group.split(", ")
for path in (root / "Capi").glob("*.lean"):
    own += ["Capi." + n for n in re.findall(r"^initialize perInterp (\w+)", path.read_text(), re.M)]
common, reason = [], None
for line in (root / "interp_cells.txt").read_text().splitlines():
    if not line:
        reason = None
    elif line.startswith("#"):
        continue
    elif reason is None:
        reason = line
    else:
        common += line.split()
bad = [f"{cells[n]}: {n} is neither in Lib/Interps.lean nor in interp_cells.txt" for n in cells if n not in own and n not in common]
bad += [f"{n}: there is no such cell" for n in [*own, *common] if n not in cells and n not in functions]
bad += [f"{n}: listed twice" for n in {n for n in [*own, *common] if [*own, *common].count(n) > 1}]
print("\n".join(bad), end="\n" if bad else "")
sys.exit(bool(bad))
