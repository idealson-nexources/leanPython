"""Write LeanPython/VM/cjk.txt, the mapping tables of the East Asian codecs.

    python3 tools/cjk_tables.py <CPython sources>

The tables are those of Modules/cjkcodecs. The file is the base64 text of a raw deflate stream which holds,
for every table named in TABLES: 256 records of eight bytes (offset of the row, first column, last column, 1 if
there is a row), then the values, on two bytes, or four in `pairD`.
"""
import base64
import re
import struct
import sys
import zlib

src = sys.argv[1] + "/Modules/cjkcodecs/"
CONST = {"U": 0xFFFE, "N": 0xFFFF, "M": 0xFFFE, "D": 0xFFFD}

# order known to LeanPython/VM/Lib/Cjk.lean
TABLES = """gb2312_decmap gbkext_decmap gbcommon_encmap gb18030ext_decmap gb18030ext_encmap
ksx1001_decmap cp949_encmap cp949ext_decmap big5_decmap big5_encmap cp950ext_decmap cp950ext_encmap
big5hkscs_decmap big5hkscs_bmp_encmap big5hkscs_nonbmp_encmap
jisx0208_decmap jisx0212_decmap jisxcommon_encmap jisx0213_1_bmp_decmap jisx0213_2_bmp_decmap jisx0213_bmp_encmap
jisx0213_1_emp_decmap jisx0213_2_emp_decmap jisx0213_emp_encmap jisx0213_pair_decmap cp932ext_decmap cp932ext_encmap""".split()

text = ""
for f in ("cn", "kr", "tw", "hk", "jp", "jisx0213_pair"):
    text += open(src + f"mappings_{f}.h").read()
text = re.sub(r"/\*.*?\*/|//[^\n]*", "", text, flags=re.S)

arrays = {}
for m in re.finditer(r"(\w+)\s*\[\s*\w*\s*\]\s*=\s*\{(.*?)\};", text, flags=re.S):
    arrays[m[1]] = m[2]


def num(tok):
    return CONST[tok] if tok in CONST else int(tok, 0)


def values(name):
    return [num(t) for t in re.findall(r"\w+", arrays[name])]


out = b""
index = []
for t in TABLES:
    vals = values("__" + t)
    wide = 4 if t == "jisx0213_pair_decmap" else 2
    rows = re.findall(r"\{\s*(\w+)\s*(?:\+\s*(\d+)\s*)?,\s*(\d+)\s*,\s*(\d+)\s*\}", arrays[t])
    assert len(rows) == 256 or t.startswith("jisx0213_pair"), (t, len(rows))
    head = b""
    for base, off, lo, hi in rows + [("0", "", "0", "0")] * (256 - len(rows)):
        head += struct.pack("<IBBBB", int(off or 0), int(lo), int(hi), base != "0", 0)
    index.append(len(out))
    out += head + struct.pack(f"<{len(vals)}{'I' if wide == 4 else 'H'}", *vals)

index.append(len(out))
for t in ("big5hkscs_phint_0", "big5hkscs_phint_12130", "big5hkscs_phint_21924"):
    v = bytes(values(t))
    out += struct.pack("<H", len(v)) + v

packed = zlib.compressobj(9, zlib.DEFLATED, -15)
data = packed.compress(out) + packed.flush()
pairs = re.findall(r"\{\s*(0x\w+)\s*,\s*(0x\w+)\s*\}", arrays["jisx0213_pair_encmap"])
ranges = re.findall(r"\{\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*\}", arrays["gb18030_to_unibmp_ranges"])
with open("LeanPython/VM/cjk.txt", "w") as f:
    f.write(" ".join(map(str, index)) + "\n")
    f.write(" ".join(str(int(a, 16)) + " " + str(int(b, 16)) for a, b in pairs) + "\n")
    f.write(" ".join(" ".join(r) for r in ranges) + "\n")
    f.write(base64.b64encode(data).decode())
print(len(out), len(data), len(pairs), len(ranges), index[-1])
