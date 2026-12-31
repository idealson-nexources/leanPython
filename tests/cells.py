"""Is every global cell known to be common to all interpreters, one that each has of its own, or one that each thread has in each of them?

    python3 tests/cells.py

Those made while a module or a class is registered, outside any function, are global too: `let running ← mkCell …` in an `initialize do` or a
`def init… : BaseIO Unit`. They are listed as `File.name`.

A cell that is forgotten would leak from one interpreter to another without a word. Those of each interpreter are in
LeanPython/VM/Lib/Interps.lean, those of a thread in one interpreter (fields of `PyThreadState` in CPython) in `snapshot` and `restore`
of LeanPython/VM/Lib/Thread.lean, the common ones, with the reason, in LeanPython/VM/interp_cells.txt.
And is what ended asked for by the functions that know of all interpreters?

What the end of an object, the allocator or a signal writes is written between two statements: such a cell is a `Late` (`VM/Value.lean`), never a `Cell`.
`LeanPythonTest/Reads.lean` finds them; here, only that no `Cell` is made of the handle of one.
"""
import pathlib
import re
import sys

root = pathlib.Path(__file__).resolve().parent.parent / "LeanPython" / "VM"
cells, functions = {}, set()
for path in sorted(root.rglob("*.lean")):
    spaces = []
    # the lines that hold the present one, by their indentation: [(indentation, does it run at once?)]
    around = []
    for number, line in enumerate(path.read_text().splitlines(), 1):
        text = line.lstrip()
        if text and not text.startswith("--"):
            indent = len(line) - len(text)
            while around and around[-1][0] >= indent:
                around.pop()
            if (m := re.match(r"let (?:mut )?([\w']+)(?: *:(?!=)[^←]*)? ← mk(Cell|Late|Dict|List|Set|U)\b", text)) and around and all(runs for _, runs in around):
                cells[f"{path.stem}.{m[1]}"] = f"{path.relative_to(root.parent.parent)}:{number}"
            around.append((indent, bool(re.match(r"(private )?(initialize\b.*|def \w+ : BaseIO Unit := )do$", line)) if indent == 0
                           else not re.search(r"\bfun\b|^let [^←]*:=", text)))
        if m := re.match(r"namespace (\S+)", line):
            spaces.append(m[1])
        elif (m := re.match(r"end (\S+)", line)) and spaces and spaces[-1].endswith(m[1]):
            spaces.pop()
        m = re.match(r"(?:@\[[^\]]*\] )?(?:private )?initialize ([\w.']+) *:(?!=) *(.*)", line)
        if not m:
            continue
        kind, _, start = m[2].partition("←")
        kind = kind.strip()
        if not (kind.startswith(("Cell", "Late", "IO.Ref")) or kind == "U" or re.match(r"\s*mk(Cell|Late|Dict|List|Set|U)\b", start)):
            continue
        inside = re.sub(r"^(Cell|Late|IO\.Ref) ", "", kind)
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
text = (root / "Lib" / "Thread.lean").read_text()
kept = re.findall(r"← ([\w.]+)\.get", re.search(r"^def snapshot.*?(?=^def )", text, re.M | re.S)[0])
back = re.findall(r"([\w.]+)\.set s\.", re.search(r"^def restore.*?\n\n", text, re.M | re.S)[0])
# the interpreter of a state never changes
kept.remove("curInterp")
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
every = [*own, *kept, *common]
late = [f"{path.relative_to(root.parent.parent)}:{number}: ask hasEnded, endedKeys or waitingObjs (Value.lean): what ended may wait for another interpreter"
        for path in sorted(root.rglob("*.lean")) if path.name != "Value.lean" for number, line in enumerate(path.read_text().splitlines(), 1)
        if re.search(r"\b(dead|away)(Keys|Objs)\.get\b(?!\)\.size)", line)]
bad = [f"{cells[n]}: {n} is neither in Lib/Interps.lean, nor in snapshot (Lib/Thread.lean), nor in interp_cells.txt" for n in cells if n not in every]
bad += [f"{n}: there is no such cell" for n in every if n not in cells and n not in functions]
bad += [f"{n}: listed twice" for n in {n for n in every if every.count(n) > 1}]
bad += [f"{n}: in only one of snapshot and restore (Lib/Thread.lean)" for n in {*kept} ^ {*back}]
bad += late
source = {path: path.read_text() for path in sorted(root.rglob("*.lean"))}
late = {m[1] for text in source.values() for m in re.finditer(r"^(?:private )?initialize ([\w.']+) : Late\b", text, re.M)}
bad += [f"{path.name}: a Cell of the handle of {n}, which is a Late" for path, text in source.items() for n in sorted(late) if re.search(rf"\b{n}\.ref\.ref\b|⟨{n}\.ref\b", text)]
print("\n".join(bad), end="\n" if bad else "")
sys.exit(bool(bad))
