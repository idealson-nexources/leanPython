#!/usr/bin/env python3
"""The table of `docs/kernel.md` (section "Every hypothesis") against the theorems' files: each field of each structure of propositions has one row there, with its kind, and no other row stands.
`--list` prints the fields that the sources have."""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
KINDS = ("C", "start", "missing", "domain", "proved", "part")


def structures(text):
    """(name, fields) of the structures whose fields are propositions."""
    space, lines, k = [], text.split("\n"), 0
    while k < len(lines):
        line = lines[k]
        if m := re.match(r"namespace (\S+)", line):
            space.append(m[1])
        elif re.match(r"section\b", line):
            space.append(None)
        elif re.match(r"end\b", line) and space:
            space.pop()
        elif m := re.match(r"structure (\S+)", line):
            head = line
            while not re.search(r"\bwhere\s*$", head):
                k += 1
                head += " " + lines[k].strip()
            # what stands after a comma outside of brackets
            above, depth, start = re.findall(r"extends (.*) where", head), 0, True
            fields = []
            for word in (above[0] if above else "").split():
                if start:
                    fields.append(f"extends {word}")
                depth += sum(map(word.count, "([{")) - sum(map(word.count, ")]}"))
                start = not depth and word.endswith(",")
            while k + 1 < len(lines) and (lines[k + 1].startswith("  ") or not lines[k + 1].strip()):
                k += 1
                if f := re.match(r"  ([\w']+(?: [\w']+)*) :(?!=)", lines[k]):
                    fields += f[1].split()
            if re.search(r": Prop (extends .* )?where", head) or m[1] in STATES:
                yield ".".join([s for s in space if s and s != "LeanPython.VM.Kernel"] + [m[1]]), fields
        k += 1


STATES = ("Facts", "ClassFacts")


def main():
    found = {}
    for path in sorted((ROOT / "LeanPython/VM").glob("Kernel*.lean")):
        for name, fields in structures(path.read_text()):
            # the form for any machine of a bundle that stands for the interpreter: `*_iff` says that they are the same
            found.setdefault(name, (path.name, fields))
    said = {n[4:] for n in found if n.startswith("Any.")} & set(found)
    found = {n: v for n, v in found.items() if not (n.startswith("Any.") and n[4:] in said) and n not in ("Laws", "Attrs")}  # those: `Dicts` and `Fields` (`dicts_iff`, `fields_iff`)
    if "--list" in sys.argv:
        for name, (path, fields) in found.items():
            print(path, name, *fields)
        return 0
    doc = (ROOT / "docs/kernel.md").read_text().split("## Every hypothesis", 1)[1].split("\n## ", 1)[0]
    rows, wrong = {}, []
    for line in doc.split("\n"):
        cells = [c.strip() for c in line.strip("|").split("|")]
        if not line.startswith("| `") or len(cells) != 4:
            continue
        bundle, fields, kind, _ = cells
        if kind not in KINDS:
            wrong.append(f"{bundle}: no kind {kind}")
        for field in re.findall(r"`([^`]+)`", fields):
            if (bundle.strip("`"), field) in rows:
                wrong.append(f"{bundle} {field}: two rows")
            rows[bundle.strip("`"), field] = kind
    # a bundle that is a definition, no structure, has the field `=`
    sources = "".join(p.read_text() for p in (ROOT / "LeanPython/VM").glob("Kernel*.lean"))
    for name, field in list(rows):
        if field == "=":
            del rows[name, field]
            if not re.search(rf"(def|abbrev) {re.escape(name.split(".")[-1])}\b", sources):
                wrong.append(f"{name}: not in the sources")
    need = {(n, f) for n, (_, fields) in found.items() for f in fields}
    wrong += [f"{n} {f}: no row" for n, f in sorted(need - set(rows))] + [f"{n} {f}: not in the sources" for n, f in sorted(set(rows) - need)]
    print(*wrong, f"{len(rows)} fields of {len(found)} bundles, {len(wrong)} wrong", sep="\n")
    return bool(wrong)


if __name__ == "__main__":
    sys.exit(main())
