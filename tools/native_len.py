#!/usr/bin/env python3
"""`len` of a list, from the C that Lean writes to a term of Lean (`docs/native-length.md`).

    python3 tools/native_len.py [--check | --slice]

Reads `lenOne` in the C file of the last build, and the functions of `lean.h` that its case of lists calls, by the syntax tree of clang (that of Lean, with the headers of Lean);
writes `LeanPython/VM/KernelLenCode.lean`, or says if that file is not what it would write. `--slice`: the C that it reads. What it does not know stops it: nothing is left out in silence."""
import hashlib
import json
import pathlib
import re
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
SOURCE = ROOT / ".lake/build/ir/LeanPython/VM/Builtins.c"
OUT = ROOT / "LeanPython/VM/KernelLenCode.lean"
NAME, CASE = "lp_LeanPython_LeanPython_VM_lenOne", "12"
# compiled elsewhere, or left aside (the allocation): parameters of the semantics
OUTSIDE = ["lean_dec_ref_cold", "lean_free_object", "lean_inc_ref_huge_n", "lean_big_size_t_to_int", "lp_lent_in", "lean_alloc_ctor"]
OFFSETS = {"m_rc": 0, "m_cs_sz": 4, "m_other": 6, "m_tag": 7}  # `lean_object`: `tests/native/len.c` looks at them, `offsetof` at the others


def stop(node, why):
    sys.exit(f"native_len: {why}: {json.dumps({k: v for k, v in node.items() if k not in ('inner', 'range', 'loc')})[:400]}")


def prefix():
    return pathlib.Path(subprocess.run(["lean", "--print-prefix"], capture_output=True, text=True, check=True, cwd=ROOT).stdout.strip())


def piece(source):
    """The function alone, with the prototypes of what it calls."""
    start = source.index(f"LEAN_EXPORT lean_object* {NAME}(lean_object* ")
    at, depth = source.index("{", start), 0
    while True:
        depth += {"{": 1, "}": -1}.get(source[at], 0)
        at += 1
        if not depth:
            break
    body = source[start:at]
    used = set(re.findall(r"\w+", body))
    protos = [l for l in source[:start].split("\n") if (m := re.match(r"(?:LEAN_EXPORT )?\w[\w* ]* (\w+)\([\w*, ]*\);$", l)) and m[1] in used]
    constants = [f"lean_object* {n};" for n in sorted(u for u in used if "___closed__" in u)]
    return body, "\n".join(["#include <lean/lean.h>", *protos, *constants, body, ""])


def tree(text, lean, extra=()):
    with tempfile.TemporaryDirectory() as d:
        file = pathlib.Path(d) / "len.c"
        file.write_text(text)
        r = subprocess.run([lean / "bin/clang", "-fsyntax-only", *extra, "-I", lean / "include", "-isystem", lean / "include/clang", "-DNDEBUG", file], capture_output=True, text=True)
        if r.returncode:
            sys.exit(r.stderr[:2000])
        return r.stdout


def strip(n):
    while n["kind"] in ("ParenExpr", "ConstantExpr"):
        n = n["inner"][0]
    return n


def number(n):
    while n["kind"] != "IntegerLiteral":
        n = n["inner"][0]
    return n["value"]


def switch(block):
    """The `switch` of the function: nothing but declarations comes before it. What comes after it is left out, as the other cases are: a run that goes there has no result."""
    left = [block]
    while left:
        n = left.pop(0)
        if n["kind"] in ("CompoundStmt", "LabelStmt"):
            left[:0] = n["inner"]
        elif n["kind"] == "SwitchStmt":
            return n
        elif n["kind"] != "DeclStmt" or any(d.get("inner") for d in n["inner"]):
            stop(n, "before the switch")


def find_case(n):
    if n.get("kind") == "CaseStmt" and number(n["inner"][0]) == CASE:
        return n["inner"][1]
    for c in n.get("inner", []):
        if r := find_case(c):
            return r


WIDTHS = {"int": (32, True), "unsigned int": (32, False), "unsigned": (32, False), "unsigned long": (64, False), "size_t": (64, False), "uint8_t": (8, False), "unsigned char": (8, False), "long": (64, True),
          "bool": (1, False), "_Bool": (1, False), "_Atomic(int)": (32, True)}


def type_of(n):
    if n["kind"] == "MemberExpr" and n["name"] in ("m_other", "m_tag"):
        return "(.int 8 false)"  # fields of 8 bits
    t = n["type"]
    q = t.get("desugaredQualType", t["qualType"]).replace("const ", "")
    if q.endswith("*"):
        return ".ptr"
    if q in WIDTHS:
        w, s = WIDTHS[q]
        return f"(.int {w} {'true' if s else 'false'})"
    if q == "void":
        return None
    stop(n, "type")


class Function:
    def __init__(self, names):
        self.names, self.vars, self.labels, self.calls = names, {}, {}, []

    def var(self, d):
        return self.vars.setdefault(d["id"], len(self.vars))

    def address(self, n):
        """The address of what C calls an lvalue."""
        n = strip(n)
        k = n["kind"]
        if k == "MemberExpr":
            of, f = strip(n["inner"][0]), n["name"]
            base = self.expr(of) if n.get("isArrow") else self.address(of)
            if f == "m_header":
                return base
            struct = of["type"].get("desugaredQualType", of["type"]["qualType"])
            off = OFFSETS.get(f, 8 if f in ("m_objs", "m_value", "m_size") else None)
            if off is None:
                stop(n, f"field of {struct}")
            return f"(.field {base} {off})"
        if k == "ArraySubscriptExpr":
            a, i = n["inner"]
            return f"(.elem {self.expr(a)} {self.expr(i)})"
        if k == "UnaryOperator" and n["opcode"] == "*":
            return self.expr(n["inner"][0])
        if k == "DeclRefExpr" and n["referencedDecl"]["name"] == "leanpy_err_":
            return ".err"
        stop(n, "address")

    def is_local(self, n):
        return n["kind"] == "DeclRefExpr" and n["referencedDecl"]["kind"] in ("VarDecl", "ParmVarDecl") and n["referencedDecl"]["name"] != "leanpy_err_"

    def expr(self, n):
        n = strip(n)
        k = n["kind"]
        inner = n.get("inner", [])
        if k == "IntegerLiteral":
            return f"(.lit {n['value']})"
        if k in ("ImplicitCastExpr", "CStyleCastExpr"):
            c, x = n["castKind"], strip(inner[0])
            if c == "LValueToRValue":
                if self.is_local(x):
                    return f"(.var {self.var(x['referencedDecl'])})"
                return f"(.load {type_of(x)} {self.address(x)})"
            if c in ("NoOp", "BitCast", "NonAtomicToAtomic", "AtomicToNonAtomic"):
                return self.expr(x)
            if c == "ArrayToPointerDecay":
                return self.address(x)
            if c in ("IntegralCast", "PointerToIntegral", "IntegralToPointer", "IntegralToBoolean"):
                t = type_of(n)
                if x["kind"] == "BinaryOperator" and c == "IntegralCast" and x["opcode"] in ("==", "!=", "<", ">", "<=", ">=") and t != ".ptr":
                    return self.expr(x)  # 0 or 1 stays what it is in any width
                return f"({'.bool' if c == 'IntegralToBoolean' else '.cast ' + t} {self.expr(x)})"
            stop(n, "cast")
        if k == "BinaryOperator":
            op, a, b = n["opcode"], *inner
            if op in ("==", "!=", "<", ">", "<=", ">="):
                names = {"==": ".eq", "!=": ".ne", "<": ".lt", "<=": ".le", ">": ".lt", ">=": ".le"}
                x, y = self.expr(a), self.expr(b)
                t = type_of(strip(a) if "type" in strip(a) else a)
                if op in (">", ">="):
                    return f"(.gt {names[op]} {t} {x} {y})"
                return f"(.bin {names[op]} {t} {x} {y})"
            names = {"+": ".add", "-": ".sub", "&": ".and", "|": ".or", "<<": ".shl", ">>": ".shr"}
            if op in names:
                return f"(.bin {names[op]} {type_of(n)} {self.expr(a)} {self.expr(b)})"
            stop(n, "operator")
        if k == "UnaryOperator":
            if n["opcode"] == "!":
                return f"(.not {self.expr(inner[0])})"
            if n["opcode"] == "&":
                return self.address(inner[0])
            if n["opcode"] == "-" and strip(inner[0])["kind"] == "IntegerLiteral":
                return f"(.neg {type_of(n)} {self.expr(inner[0])})"
            stop(n, "operator")
        if k == "ConditionalOperator":
            return f"(.cond {' '.join(self.expr(c) for c in inner)})"
        if k == "UnaryExprOrTypeTraitExpr" and n.get("name") == "sizeof":
            if n.get("argType", {}).get("qualType", "").endswith("*"):
                return "(.lit 8)"
            stop(n, "sizeof")
        if k == "CallExpr":
            f = inner[0]
            while f["kind"] != "DeclRefExpr":
                f = f["inner"][0]
            f = f["referencedDecl"]["name"]
            if f == "__builtin_expect":
                return self.expr(inner[1])
            if f == "__builtin_unreachable":
                return ".unreachable"
            self.calls.append(f)
            return f"(.call {self.names(f)} {self.several(inner[1:])})"
        if k == "StmtExpr":
            *ss, last = inner[0]["inner"]
            return f"(.block {self.stmts(ss)} {self.expr(last)})"
        if k == "AtomicExpr":
            p, x = (self.expr(c) for c in (inner[0], inner[2]))
            return f"(.fetchSub {p} {x})"
        stop(n, "expression")

    def several(self, l):
        return ".nil" if not l else f"(.cons {self.expr(l[0])} {self.several(l[1:])})"

    def stmts(self, l):
        out = ".nil"
        for s in reversed([t for n in l for t in self.stmt(n)]):
            out = f"(.cons {s} {out})"
        return out

    def body(self, n):
        return self.stmts(n["inner"] if n["kind"] == "CompoundStmt" else [n])

    def stmt(self, n):
        k = n["kind"]
        inner = n.get("inner", [])
        if k in ("NullStmt",):
            return []
        if k == "CompoundStmt":
            return [f"(.seq {self.stmts(inner)})"]
        if k == "DeclStmt":
            out = []
            for d in inner:
                if d["kind"] == "VarDecl" and d.get("storageClass") != "extern":
                    i = self.var(d)
                    if d.get("inner"):
                        out.append(f"(.set {i} {self.expr(d['inner'][0])})")
                elif d["kind"] not in ("VarDecl", "FunctionDecl"):
                    stop(d, "declaration")
            return out
        if k == "ReturnStmt":
            return [f"(.ret {self.expr(inner[0])})" if inner else ".leave"]
        if k == "IfStmt":
            return [f"(.ite {self.expr(inner[0])} {self.body(inner[1])} {self.body(inner[2]) if len(inner) > 2 else '.nil'})"]
        if k == "GotoStmt":
            return [f"(.goto {self.labels.setdefault(n['targetLabelDeclId'], len(self.labels))})"]
        if k == "LabelStmt":
            return [f"(.label {self.labels.setdefault(n['declId'], len(self.labels))} {self.body(inner[0])})"]
        if k in ("BinaryOperator", "CompoundAssignOperator") and n["opcode"] in ("=", "-="):
            to, x = strip(inner[0]), self.expr(inner[1])
            if n["opcode"] == "-=":
                t, r = type_of(to), n["computeResultType"]["qualType"]
                if r != "int":
                    stop(n, "width of -=")
                a = self.address(to)
                return [f"(.store {t} {a} (.bin .sub {t} (.load {t} {a}) {x}))"]
            if self.is_local(to):
                return [f"(.set {self.var(to['referencedDecl'])} {x})"]
            return [f"(.store {type_of(to)} {self.address(to)} {x})"]
        return [f"(.eval {self.expr(n)})"]


def main():
    lean = prefix()
    source = SOURCE.read_text()
    body, text = piece(source)
    if "--slice" in sys.argv:
        return print(text)
    offs = "".join(f"_Static_assert(offsetof({t}, {f}) == {o}, \"\");\n" for t, f, o in [("lean_object", "m_rc", 0), ("lean_ctor_object", "m_objs", 8), ("lean_ref_object", "m_value", 8), ("lean_array_object", "m_size", 8)])
    unit = json.loads(tree(text + "#include <stddef.h>\n" + offs, lean, ("-Xclang", "-ast-dump=json")))
    functions = {d["name"]: d for d in unit["inner"] if d["kind"] == "FunctionDecl" and any(c["kind"] == "CompoundStmt" for c in d.get("inner", []))}
    order, texts = [], {}

    def index(f):
        if f in OUTSIDE:
            return f"{f}'"
        if f not in texts:
            translate(f)
        return f"{f}"

    def translate(f):
        if f not in functions:
            sys.exit(f"native_len: {f} is compiled elsewhere, and is not among those that are left aside")
        texts[f] = None
        d, me = functions[f], Function(index)
        params = [me.var(p) for p in d["inner"] if p["kind"] == "ParmVarDecl"]
        block = next(c for c in d["inner"] if c["kind"] == "CompoundStmt")
        if f == NAME:
            chosen = switch(block)
            t = type_of(strip(chosen["inner"][0]))
            code = f"(.cons (.ite (.bin .eq {t} {me.expr(chosen['inner'][0])} (.lit {CASE})) {me.body(find_case(chosen))} .nil) (.cons (.eval .unreachable) .nil))"
        else:
            code = me.body(block)
        texts[f] = (params, code)
        order.append(f)

    translate(NAME)
    lines = ["/- Made by `tools/native_len.py`: do not edit. `lenOne` for a list, as Lean writes it in C (`.lake/build/ir/LeanPython/VM/Builtins.c`), and the functions of `lean.h` that it calls: the syntax tree of clang, as data. `docs/native-length.md`.",
             f"The function: SHA-256 {hashlib.sha256(re.sub(r'(v_\w*?)_[0-9]+_', r'\1', body).encode()).hexdigest()}, its variables without their numbers. `lean.h`: {hashlib.sha256((lean / 'include/lean/lean.h').read_bytes()).hexdigest()}. -/",
             "import LeanPython.VM.KernelC", "set_option autoImplicit false", "namespace LeanPython.VM.Kernel.C", "",
             "/-- The functions that are compiled elsewhere have the numbers from here on. -/", "abbrev ext : Nat := 100"]
    lines += [f"/-- `{f}`. -/\nabbrev {f}' : Nat := ext + {i}" for i, f in enumerate(OUTSIDE)]
    short = {NAME: "lenList"}
    for i, f in enumerate(order):
        params, code = texts[f]
        n = short.get(f, f)
        lines += ["", f"/-- `{f}`{', where the tag is 12: the other cases are left out, a run that goes there has no result' if f == NAME else ''}. -/", f"abbrev {n} : Nat := {i}", f"def {n}.code : Fn := ⟨{params}, {code}⟩"]
    lines += ["", "/-- The functions, by their numbers. -/", "def functions : Nat → Option Fn"]
    lines += [f"  | {i} => some {short.get(f, f)}.code" for i, f in enumerate(order)] + ["  | _ => none", "end LeanPython.VM.Kernel.C", ""]
    new = "\n".join(lines)
    if "--check" in sys.argv:
        same = OUT.read_text() == new
        print(f"{len(order)} functions, {'the same' if same else 'NOT what LeanPython/VM/KernelLenCode.lean says'}")
        sys.exit(not same)
    OUT.write_text(new)
    print(f"{len(order)} functions, {len(new)} characters")


main()
