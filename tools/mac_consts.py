"""Writes `tableMac` of LeanPython/VM/Lib/Consts.lean: the integer constants of system modules on macOS, for the modules that `table` (Linux) names.

usage, on macOS, with CPython 3.12: python3.12 tools/mac_consts.py            writes the file again
                                    python3.12 tools/mac_consts.py --check    only tells whether it would change"""
import importlib
import os
import re
import sys
import textwrap

FILE = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "LeanPython/VM/Lib/Consts.lean")
if sys.platform != "darwin" or sys.version_info[:2] != (3, 12):
    sys.exit("CPython 3.12 on macOS is needed")
source = open(FILE).read()
linux = source[source.index("def table "):source.index("/-- The same on macOS. -/")]
out = []
for m in re.finditer(r'\("(\w+)",\s*"((?:[^"\\]|\\.|\\\n)*)"\)', linux):
    name = m[1]
    if name.endswith("_names"):
        found = dict(getattr(os, name))
    elif name in ("zlib", "_lzma"):
        # these do not come from the system
        found = dict(p.split("=") for p in m[2].replace("\\\n", "").split())
    else:
        found = {k: v for k, v in vars(importlib.import_module(name)).items()
                 if isinstance(v, int) and not isinstance(v, bool) and re.fullmatch(r"_?[A-Z]\w*", k)}
    text = " ".join(f"{k}={int(v)}" for k, v in sorted(found.items()))
    lines = textwrap.wrap(text, 150, break_long_words=False, break_on_hyphens=False)
    out.append(f'  ("{name}", "' + " \\\n    ".join(lines) + '")')
begin, end = source.index("def tableMac "), source.index("def parse ")
new = source[:begin] + "def tableMac : List (String × String) := [\n" + ",\n".join(out) + "]\n\n" + source[end:]
if "--check" in sys.argv:
    sys.exit("the table changes" if new != source else 0)
with open(FILE, "w") as f:
    f.write(new)
