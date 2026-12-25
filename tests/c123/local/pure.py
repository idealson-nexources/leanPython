# D1, D2, B1, B2, before the common corpus comes: a preparation, which closes no case. The function of B1 and B2 is cut from Odoo's file, whose path is the argument.
import ast, hashlib, json, sys
def row(case, observable, value): print(json.dumps({"case": case, "mode": "isolated", "step": 1, "observable": observable, "value": value, "types": [type(v).__name__ for v in value] if isinstance(value, list) else type(value).__name__}))
d = {}
for k in [2, "2", 1, 2]: d[k] = None
row("D1", "keys", list(d))
row("D2", "labels", [l for _, l in sorted([(2, "a"), (1, "b"), (2, "c")], key=lambda p: p[0], reverse=True)])
source = open(sys.argv[1], encoding="utf-8").read()
node = next(n for n in ast.parse(source).body if isinstance(n, ast.FunctionDef) and n.name == "get_barcode_check_digit")
text = ast.get_source_segment(source, node)
print(json.dumps({"source": hashlib.sha256(source.encode()).hexdigest(), "function": hashlib.sha256(text.encode()).hexdigest()}))
names = {}; exec(compile(text, "barcode.py", "exec"), names)
row("B1", "digit", names["get_barcode_check_digit"]("120"))
row("B2", "digit", names["get_barcode_check_digit"]("129"))
print("END")
