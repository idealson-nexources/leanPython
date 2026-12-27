"""Find the places of LeanPython/VM that look at a text and know only one of its two forms.

    python3 tests/texts.py

A text is `.str s`, or `.wide s` when its spelling holds a mark: some characters of a private plane, which stand for surrogates otherwise, are
written in two parts (LeanPython/VM/Points.lean). A place that forgets `.wide` says "not a text" of a text, so:
- a pattern `.str x`, `.str _` or `.text t` has `.wide` beside it, or the value goes through `text?`;
Making a text needs no check here: `.str` asks for the proof that there is no mark, `.lit "…"` finds it for a literal, `mkText s` looks and chooses the form.
Files where `.str` is something else, or where the reason is the same everywhere, are in `FILES`; other places end with `-- one form: why`.
"""
import pathlib
import re
import sys

FILES = {
    # another type has a constructor of this name
    "Bytecode/Codegen.lean": "constants of the syntax tree", "Bytecode/Flow.lean": "constants of the syntax tree", "Bytecode/Op.lean": "constants of the syntax tree",
    "Bytecode/CodeType.lean": "constants of the syntax tree", "Bytecode/TestApi.lean": "constants of the syntax tree", "Bytecode/Spec.lean": "keys of the specialized forms, which leave `.wide` to the general one",
    "Parse.lean": "tokens", "Tokens.lean": "tokens", "Grammar.lean": "tokens",
    "Lib/InitConfig.lean": "values of the configuration", "Lib/Tracemalloc.lean": "kinds of objects",
    # a method of `str` on a text with a mark works on another spelling, which has none (`swapped`, Ops.lean)
    "Text.lean": "methods of `str`, called through `swapped`", "Strings.lean": "methods of `str`, called through `swapped`",
    "Lib.lean": "files of the library", "Vfs.lean": "files of the library",
    "NdArray.lean": "names of the replacement of numpy: others are refused", "Native.lean": "names of our modules",
}
MARK = "one form: "
PLACE = re.compile(r"(?<![\w)\]])(?:Value)?\.(?:str|text)\b(?![?] | \"|\")")
PROVED = re.compile(r"\(h := ")

root = pathlib.Path(__file__).resolve().parent.parent / "LeanPython" / "VM"
bad = 0
for path in sorted(root.rglob("*.lean")):
    name = str(path.relative_to(root))
    if name in FILES:
        continue
    lines = path.read_text().splitlines()
    for i, line in enumerate(lines):
        if MARK in line or "__asm__" in line or PROVED.search(line) or line.lstrip().startswith(("--", "/--")):
            continue
        # the other form may stand in the alternative before or after
        if PLACE.search(line.split(" -- ")[0]) and not any(".wide" in x for x in lines[max(i - 1, 0):i + 2]):
            bad += 1
            print(f"{path.relative_to(root.parent.parent)}:{i + 1}: {line.strip()}")
sys.exit(bad > 0)
