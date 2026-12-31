#!/usr/bin/env python3
"""`len` of a list, from the C that Lean writes to a term of Lean (`docs/native-length.md`).

    python3 tools/native_len.py [--check | --slice]

Reads `lenOne` in the C file of the last build, and the functions of `lean.h` that its case of lists calls, by the syntax tree of clang (that of Lean, with the headers of Lean);
writes `LeanPython/VM/KernelLenCode.lean`, or says if that file is not what it would write. `--slice`: the C that it reads.

What is taken is written here: the kinds of nodes with the keys that clang gives them, the types, the storage of variables, the casts, the operators, the fields, the one atomic operation.
Anything else stops the tool, which names the line (`tests/native/refused.py` tries it). So is C whose order of evaluation could be seen."""
import hashlib
import json
import os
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

# each kind of node that is taken, and the keys that clang may give it besides those of `ALWAYS`: another key says something that nobody has thought of here
ALWAYS = {"id", "kind", "inner", "range", "loc", "line", "file"}
VALUE = {"type", "valueCategory"}
KEYS = {
    "FunctionDecl": {"isUsed", "isReferenced", "name", "mangledName", "type", "storageClass", "inline", "parentDeclContextId", "previousDecl"},
    "ParmVarDecl": {"isUsed", "isReferenced", "name", "type"},
    "VarDecl": {"isUsed", "isReferenced", "name", "mangledName", "type", "storageClass", "init", "parentDeclContextId", "previousDecl"},
    "AlwaysInlineAttr": set(), "VisibilityAttr": {"visibility"}, "CompoundStmt": set(), "NullStmt": set(), "DeclStmt": set(), "ReturnStmt": set(), "SwitchStmt": set(), "CaseStmt": set(), "DefaultStmt": set(),
    "IfStmt": {"hasElse"}, "GotoStmt": {"targetLabelDeclId"}, "LabelStmt": {"name", "declId"},
    "ParenExpr": VALUE, "ConstantExpr": VALUE | {"value"}, "IntegerLiteral": VALUE | {"value"}, "DeclRefExpr": VALUE | {"referencedDecl"},
    "ImplicitCastExpr": VALUE | {"castKind", "isPartOfExplicitCast"}, "CStyleCastExpr": VALUE | {"castKind"},
    "MemberExpr": VALUE | {"name", "isArrow", "referencedMemberDecl"}, "ArraySubscriptExpr": VALUE, "UnaryExprOrTypeTraitExpr": VALUE | {"name", "argType"},
    "BinaryOperator": VALUE | {"opcode"}, "CompoundAssignOperator": VALUE | {"opcode", "computeLHSType", "computeResultType"}, "UnaryOperator": VALUE | {"isPostfix", "opcode", "canOverflow"},
    "ConditionalOperator": VALUE, "CallExpr": VALUE, "StmtExpr": VALUE, "AtomicExpr": VALUE | {"name"},
}
CHILDREN = {"ReturnStmt": (0, 1), "IfStmt": (2, 3), "LabelStmt": (1, 1), "ParenExpr": (1, 1), "ConstantExpr": (1, 1), "ImplicitCastExpr": (1, 1), "CStyleCastExpr": (1, 1), "MemberExpr": (1, 1), "ArraySubscriptExpr": (2, 2),
            "BinaryOperator": (2, 2), "CompoundAssignOperator": (2, 2), "UnaryOperator": (1, 1), "ConditionalOperator": (3, 3), "StmtExpr": (1, 1), "AtomicExpr": (3, 3), "SwitchStmt": (2, 2), "CaseStmt": (2, 2), "DefaultStmt": (1, 1)}
# the types of values: bits and sign
INTEGERS = {"int": (32, True), "unsigned int": (32, False), "unsigned long": (64, False), "long": (64, True), "unsigned char": (8, False), "bool": (1, False)}
POINTERS = {"lean_object *", "lean_object **", "lean_ctor_object *", "lean_array_object *", "lean_ref_object *", "int *", "_Atomic(int) *"}
# (what is pointed at, field, its type as clang writes it) -> its offset, and its type if it is a field of bits. `tests/native/len.c` looks at `m_other` and `m_tag`, `offsetof` at the others
FIELDS = {("lean_object *", "m_rc", "int"): (0, None), ("lean_object *", "m_other", "unsigned int"): (6, (8, False)), ("lean_object *", "m_tag", "unsigned int"): (7, (8, False)),
          ("lean_ctor_object *", "m_objs", "lean_object *[]"): (8, None), ("lean_array_object *", "m_size", "unsigned long"): (8, None), ("lean_ref_object *", "m_value", "lean_object *"): (8, None)}
# the casts, besides those from an integer to an integer
CASTS = {("BitCast", "lean_object *", "lean_ctor_object *"), ("BitCast", "lean_object *", "lean_array_object *"), ("BitCast", "lean_object *", "lean_ref_object *"), ("BitCast", "int *", "_Atomic(int) *"),
         ("NoOp", "unsigned long", "unsigned long"), ("ArrayToPointerDecay", "lean_object *[]", "lean_object **"), ("PointerToIntegral", "lean_object *", "unsigned long"), ("IntegralToPointer", "unsigned long", "lean_object *"),
         *(("IntegralToBoolean", t, "bool") for t in INTEGERS if t != "bool")}
COMPARE = {"==": ".eq", "!=": ".ne", "<": ".lt", "<=": ".le", ">": ".lt", ">=": ".le"}
OPERATORS = {("+", "int"): ".add", ("+", "unsigned int"): ".add", ("-", "int"): ".sub", ("&", "int"): ".and", ("&", "unsigned long"): ".and", ("|", "unsigned long"): ".or", ("<<", "unsigned long"): ".shl",
             (">>", "unsigned long"): ".shr", (">>", "int"): ".shr"}
ERR = "leanpy_err_"  # an object of which only the address is taken
BUILTINS = ("__builtin_expect", "__builtin_unreachable")
# lines for the preprocessor before the function, in the file that Lean writes
BEFORE = re.compile(r'#include <lean/lean\.h>|#if defined\(__clang__\)|#pragma (clang|GCC) diagnostic ignored "-W[\w-]+"|#elif defined\(__GNUC__\) && !defined\(__CLANG__\)|#endif|#ifdef __cplusplus')


class Refused(Exception):
    pass


def stop(node, why):
    raise Refused(f"{node.get('file', '?')}:{node.get('line', '?')}: {node['kind']}: {why}")


def look(n, *kinds):
    """The node, if it is of these kinds and all that clang says of it is known."""
    k = n["kind"]
    if k not in KEYS or (kinds and k not in kinds):
        stop(n, "not a kind of node that is taken here")
    if more := set(n) - KEYS[k] - ALWAYS:
        stop(n, f"{sorted(more)}: not known here")
    low, high = CHILDREN.get(k, (0, 1 << 30))
    if not low <= len(n.get("inner", [])) <= high:
        stop(n, f"{len(n.get('inner', []))} parts")
    if any("kind" not in c for c in n.get("inner", [])):
        stop(n, "a part that is missing")
    return n


def places(unit):
    """`file` and `line` in each node: clang writes them only where they change."""
    now = {}

    def see(d):
        for k in ("spellingLoc", "expansionLoc"):
            if k in d:
                see(d[k])
        if "file" in d:
            now["file"] = os.path.basename(d["file"])
        if "line" in d:
            now["line"] = d["line"]
        return dict(now)

    def walk(n):
        if "loc" in n:
            see(n["loc"])
        at = {}
        if "range" in n:
            at = see(n["range"]["begin"])
            see(n["range"]["end"])
        for c in n.get("inner", []):
            walk(c)
        n.update(at)
    walk(unit)


def canon(n, key="type"):
    """The type, as C has it: without the names of `typedef`, nor `const` before it (`volatile` stays, and is refused)."""
    t = n[key]
    return t.get("desugaredQualType", t["qualType"]).removeprefix("const ")


def value(n):
    """The type of a value, for Lean."""
    t = canon(n)
    if t in INTEGERS:
        return of_type(*INTEGERS[t])
    if t in POINTERS:
        return ".ptr"
    stop(n, f"the type `{t}`")


def of_type(w, s):
    return f"(.int {w} {'true' if s else 'false'})"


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
    for l in source[:start].split("\n"):
        if l.lstrip().startswith("#") and not BEFORE.fullmatch(l.strip()):
            raise Refused(f"before the function: {l[:200]}")
    used = set(re.findall(r"\w+", body))
    protos = [l for l in source[:start].split("\n") if (m := re.match(r"(?:LEAN_EXPORT )?\w[\w* ]* (\w+)\([\w*, ]*\);$", l)) and m[1] in used]
    constants = [f"lean_object* {n};" for n in sorted(u for u in used if "___closed__" in u)]
    return body, "\n".join(["#include <lean/lean.h>", *protos, *constants, body, ""])


def tree(text, lean, extra=()):
    with tempfile.TemporaryDirectory() as d:
        file = pathlib.Path(d) / "len.c"
        file.write_text(text)
        r = subprocess.run([lean / "bin/clang", "-fsyntax-only", *extra, "-I", lean / "include", "-isystem", lean / "include/clang", "-DNDEBUG", "-DLEAN_EXPORTING", file], capture_output=True, text=True)
        if r.returncode:
            sys.exit(r.stderr[:2000])
        return r.stdout


def strip(n):
    while n["kind"] in ("ParenExpr", "ConstantExpr"):
        n = look(n)["inner"][0]
    return n


def switch(block):
    """The `switch` of the function: nothing but declarations comes before it. What comes after it is left out, as the other cases are: a run that goes there has no result."""
    left = [block]
    while left:
        n = look(left.pop(0), "CompoundStmt", "LabelStmt", "SwitchStmt", "DeclStmt")
        if n["kind"] == "SwitchStmt":
            return n
        if n["kind"] != "DeclStmt":
            left[:0] = n["inner"]
        elif any(local(d) for d in n["inner"]):
            stop(n, "a value is given before the `switch`")
    stop(block, "no `switch`")


def find_case(n):
    """The block of our case, which stands in the `switch` itself. A run that goes out of it has no result."""
    for c in look(n["inner"][1], "CompoundStmt")["inner"]:
        while c["kind"] == "CaseStmt":
            of, c = look(c)["inner"]
            of = strip(of)
            if of["kind"] == "ImplicitCastExpr" and look(of)["castKind"] == "IntegralCast":
                of = strip(of["inner"][0])
            if look(of, "IntegerLiteral")["value"] == CASE:
                return look(c, "CompoundStmt")
    stop(n, f"no case {CASE}")


def local(d):
    """A variable of the function: has it a value?"""
    look(d, "VarDecl")
    if "storageClass" in d:
        if d["storageClass"] == "extern" and d["name"] == ERR and canon(d) == "struct lean_object" and "init" not in d and not d.get("inner"):
            return False
        stop(d, f"a variable that is `{d['storageClass']}`")
    value(d)
    if "init" not in d:
        if d.get("inner"):
            stop(d, "an attribute")
        return False
    if d["init"] != "c" or len(d["inner"]) != 1:
        stop(d, "how it is given its value")
    return True


class Function:
    def __init__(self, index, effects):
        self.index, self.effects, self.vars, self.labels = index, effects, {}, {}
        self.seen = set()  # what was read and written: `r`, `w` for the memory, `lr`, `lw` for the variables

    def declare(self, d):
        return self.vars.setdefault(d["id"], len(self.vars))

    def apart(self, n, *parts):
        """Parts that C runs in any order: none may write what another one reads or writes."""
        out, before = [], self.seen
        done = set()
        for part in parts:
            self.seen = set()
            out.append(part())
            for w, r in (("w", "r"), ("lw", "lr")):
                if (w in self.seen and done & {w, r}) or (w in done and self.seen & {w, r}):
                    stop(n, "the order of its parts could be seen")
            done |= self.seen
        self.seen = before | done
        return out

    def variable(self, n):
        """The number of the variable of this function that `n` names, if it is one."""
        if n["kind"] != "DeclRefExpr":
            return None
        d = look(n)["referencedDecl"]
        if d["kind"] in ("VarDecl", "ParmVarDecl") and d["id"] in self.vars:
            return self.vars[d["id"]]
        stop(n, f"`{d.get('name')}` is no variable of this function")

    def address(self, n):
        """The address of what C calls an lvalue, its type for Lean, and its type."""
        n = strip(n)
        if n["kind"] == "MemberExpr":
            of, t = look(n)["inner"][0], canon(n)
            if not n["isArrow"] or (canon(of), n["name"], t) not in FIELDS:
                stop(n, f"the field `{n['name']}`, `{t}`, by {'`->`' if n['isArrow'] else '`.`'} of `{canon(of)}`")
            off, bits = FIELDS[canon(of), n["name"], t]
            return f"(.field {self.expr(of)} {off})", of_type(*bits) if bits else None if t.endswith("[]") else value(n)
        if n["kind"] == "ArraySubscriptExpr":
            a, i = look(n)["inner"]
            if (canon(a), canon(i), canon(n)) != ("lean_object **", "unsigned int", "lean_object *"):
                stop(n, f"an item of `{canon(a)}` by `{canon(i)}`")
            x, y = self.apart(n, lambda: self.expr(a), lambda: self.expr(i))
            return f"(.elem {x} {y})", ".ptr"
        stop(n, "an address that is not taken here")

    def pointed(self, n):
        """`&x`."""
        x = strip(n["inner"][0])
        if x["kind"] == "DeclRefExpr" and look(x)["referencedDecl"]["name"] == ERR and x["referencedDecl"]["kind"] == "VarDecl" and x["referencedDecl"]["id"] not in self.vars:
            return ".err"
        if (canon(x), canon(n)) == ("int", "int *"):
            return self.address(x)[0]
        stop(n, "an address that is not taken here")

    def cast(self, n):
        c, x, t = n["castKind"], strip(n["inner"][0]), canon(n)
        if c == "LValueToRValue":
            if canon(x) != t:
                stop(n, f"`{canon(x)}` read as `{t}`")
            if x["kind"] == "DeclRefExpr":
                self.seen.add("lr")
                return f"(.var {self.variable(x)})"
            a, is_ = self.address(x)
            self.seen.add("r")
            return f"(.load {is_ or stop(n, 'an array')} {a})"
        if c == "IntegralCast" and canon(x) in INTEGERS and t in INTEGERS and t != "bool":
            if x["kind"] == "BinaryOperator" and x["opcode"] in COMPARE:
                return self.expr(x)  # 0 or 1 stays what it is in any width
            return f"(.cast {value(n)} {self.expr(x)})"
        if (c, canon(x), t) not in CASTS:
            stop(n, f"the cast {c} from `{canon(x)}` to `{t}`")
        if c in ("NoOp", "BitCast"):
            return self.expr(x)
        if c == "ArrayToPointerDecay":
            return self.address(x)[0]
        return f"({'.bool' if c == 'IntegralToBoolean' else '.cast ' + value(n)} {self.expr(x)})"

    def binary(self, n):
        op, (a, b) = n["opcode"], n["inner"]
        t = canon(n)
        if op in COMPARE:
            of = canon(a)
            if of != canon(b) or t != "int" or not (of in INTEGERS or (of == "lean_object *" and op in ("==", "!="))):
                stop(n, f"`{of}` {op} `{canon(b)}`")
            head = f"{'.gt' if op[0] == '>' else '.bin'} {COMPARE[op]} {value(a)}"
        else:
            if (op, t) not in OPERATORS or canon(a) != t or (canon(b) != t and (op not in ("<<", ">>") or canon(b) not in INTEGERS)):
                stop(n, f"`{canon(a)}` {op} `{canon(b)}`, `{t}`")
            head = f".bin {OPERATORS[op, t]} {value(n)}"
        x, y = self.apart(n, lambda: self.expr(a), lambda: self.expr(b))
        return f"({head} {x} {y})"

    def unary(self, n):
        x, op = strip(n["inner"][0]), n["opcode"]
        if op == "!" and canon(x) in INTEGERS:
            return f"(.not {self.expr(x)})"
        if op == "&":
            return self.pointed(n)
        if op == "-" and x["kind"] == "IntegerLiteral" and canon(n) == canon(x) == "int":
            return f"(.neg {value(n)} {self.expr(x)})"
        stop(n, f"{op} `{canon(x)}`")

    def call(self, n):
        f, *args = n["inner"]
        look(f, "ImplicitCastExpr")
        name = look(f["inner"][0], "DeclRefExpr")["referencedDecl"]
        if f["castKind"] not in ("FunctionToPointerDecay", "BuiltinFnToFnPtr") or name["kind"] != "FunctionDecl":
            stop(n, "a call of something that is not a function by its name")
        name = name["name"]
        if f["castKind"] == "BuiltinFnToFnPtr" or name.startswith("__"):
            if name not in BUILTINS:
                stop(n, f"`{name}`")
            if name == "__builtin_unreachable":
                return ".unreachable"
            look(strip(args[1])["inner"][0], "IntegerLiteral")
            return self.expr(args[0])
        given = self.apart(n, *(lambda a=a: self.expr(a) for a in args))
        i = self.index(n, name)
        self.seen |= self.effects(name)
        out = ".nil"
        for x in reversed(given):
            out = f"(.cons {x} {out})"
        return f"(.call {i} {out})"

    def expr(self, n):
        n = look(strip(n))
        k = n["kind"]
        inner = n.get("inner", [])
        if k == "IntegerLiteral":
            value(n)
            return f"(.lit {n['value']})"
        if k in ("ImplicitCastExpr", "CStyleCastExpr"):
            return self.cast(n)
        if k == "BinaryOperator":
            return self.binary(n)
        if k == "UnaryOperator":
            return self.unary(n)
        if k == "ConditionalOperator":
            if not canon(inner[1]) == canon(inner[2]) == canon(n) or canon(inner[0]) not in INTEGERS:
                stop(n, "its types")
            return f"(.cond {' '.join(self.expr(c) for c in inner)})"
        if k == "UnaryExprOrTypeTraitExpr":
            if n["name"] != "sizeof" or n.get("argType", {}).get("qualType") not in ("void *", "lean_object *") or inner:
                stop(n, "of what")
            return "(.lit 8)"
        if k == "CallExpr":
            return self.call(n)
        if k == "StmtExpr":
            *ss, last = look(inner[0], "CompoundStmt")["inner"]
            return f"(.block {self.stmts(ss)} {self.expr(last)})"
        if k == "AtomicExpr":
            p, order, x = inner
            o = look(order, "DeclRefExpr")["referencedDecl"]
            if n["name"] != "__c11_atomic_fetch_sub" or (o["kind"], o["name"]) != ("EnumConstantDecl", "memory_order_relaxed") or (canon(p), canon(x), canon(n)) != ("_Atomic(int) *", "int", "int"):
                stop(n, f"{n['name']}, {o['name']}, `{canon(p)}`, `{canon(x)}`")
            a, b = self.apart(n, lambda: self.expr(p), lambda: self.expr(x))
            self.seen |= {"r", "w"}
            return f"(.fetchSub {a} {b})"
        stop(n, "not taken as an expression")

    def stmts(self, l):
        out = ".nil"
        for s in reversed([t for n in l for t in self.stmt(n)]):
            out = f"(.cons {s} {out})"
        return out

    def body(self, n):
        return self.stmts(look(n)["inner"] if n["kind"] == "CompoundStmt" else [n])

    def assign(self, n):
        to, x = strip(n["inner"][0]), n["inner"][1]
        if canon(to) != canon(n):
            stop(n, "its types")
        if n["opcode"] == "=" and canon(x) == canon(to):
            if to["kind"] == "DeclRefExpr":
                i, e = self.variable(to), self.expr(x)
                self.seen.add("lw")
                return f"(.set {i} {e})"
            (a, t), e = self.apart(n, lambda: self.address(to), lambda: self.expr(x))
            self.seen.add("w")
            return f"(.store {t or stop(n, 'an array')} {a} {e})"
        if n["opcode"] == "-=" and to["kind"] == "MemberExpr" and {canon(n, "computeLHSType"), canon(n, "computeResultType"), canon(to), canon(x)} == {"int"}:
            (a, t), e = self.apart(n, lambda: self.address(to), lambda: self.expr(x))
            if self.seen & {"w"}:
                stop(n, "a write besides its own")
            self.seen |= {"r", "w"}
            return f"(.store {t} {a} (.bin .sub {t} (.load {t} {a}) {e}))"
        stop(n, f"`{canon(to)}` {n['opcode']} `{canon(x)}`")

    def stmt(self, n):
        k = look(n)["kind"]
        inner = n.get("inner", [])
        if k == "NullStmt":
            return []
        if k == "CompoundStmt":
            return [f"(.seq {self.stmts(inner)})"]
        if k == "DeclStmt":
            out = []
            for d in inner:
                if d["kind"] == "FunctionDecl":  # a prototype: which function it is, the call says
                    if any(c["kind"] != "ParmVarDecl" for c in look(d).get("inner", [])) or d.get("storageClass") != "extern":
                        stop(d, "not a prototype")
                    continue
                has = local(d)
                if "storageClass" not in d:
                    e = self.expr(d["inner"][0]) if has else None
                    if has and canon(d["inner"][0]) != canon(d):
                        stop(d, "its types")
                    i = self.declare(d)
                    if has:
                        out.append(f"(.set {i} {e})")
            return out
        if k == "ReturnStmt":
            return [f"(.ret {self.expr(inner[0])})" if inner else ".leave"]
        if k == "IfStmt":
            if len(inner) != 2 + n.get("hasElse", False) or canon(inner[0]) not in INTEGERS:
                stop(n, "its parts")
            return [f"(.ite {self.expr(inner[0])} {self.body(inner[1])} {self.body(inner[2]) if len(inner) > 2 else '.nil'})"]
        if k == "GotoStmt":
            return [f"(.goto {self.labels.setdefault(n['targetLabelDeclId'], len(self.labels))})"]
        if k == "LabelStmt":
            return [f"(.label {self.labels.setdefault(n['declId'], len(self.labels))} {self.body(inner[0])})"]
        if (k == "BinaryOperator" and n["opcode"] == "=") or k == "CompoundAssignOperator":
            return [self.assign(n)]
        return [f"(.eval {self.expr(n)})"]


def translate(text, lean, name=NAME, case=True):
    """The functions of a text in C, from `name` on: in order, with their parameters and their bodies. `Refused` if there is anything that is not taken. `case`: only our case of the `switch` of `name`."""
    offs = "".join(f"_Static_assert(offsetof({t}, {f}) == {o}, \"\");\n" for t, f, o in [("lean_object", "m_rc", 0), ("lean_ctor_object", "m_objs", 8), ("lean_ref_object", "m_value", 8), ("lean_array_object", "m_size", 8)])
    unit = json.loads(tree(text + "#include <stddef.h>\n" + offs, lean, ("-Xclang", "-ast-dump=json")))
    places(unit)
    functions = {d["name"]: d for d in unit["inner"] if d["kind"] == "FunctionDecl" and any(c["kind"] == "CompoundStmt" for c in d.get("inner", []))}
    order, texts, effects = [], {}, {}

    def index(at, f):
        if f in OUTSIDE:
            return f"{f}'"
        if f not in functions:
            stop(at, f"`{f}` is compiled elsewhere, and is not among those that are left aside")
        if f in texts and f not in effects:
            stop(at, f"`{f}` calls itself")
        if f not in texts:
            one(f)
        return f

    def one(f):
        texts[f] = None
        d, me = look(functions[f]), Function(index, lambda g: {"r", "w"} if g in OUTSIDE else effects[g])
        if d.get("storageClass", "static") != "static":
            stop(d, f"a function that is `{d['storageClass']}`")
        params, rest = [], [c for c in d["inner"] if c["kind"] != "CompoundStmt"]
        block = next(c for c in d["inner"] if c["kind"] == "CompoundStmt")
        for p in rest:
            if look(p, "ParmVarDecl", "AlwaysInlineAttr", "VisibilityAttr")["kind"] == "ParmVarDecl":
                if value(p) and p.get("inner"):
                    stop(p, "an attribute")
                params.append(me.declare(p))
        if f == name and case:
            chosen = switch(block)
            on = chosen["inner"][0]
            code = f"(.cons (.ite (.bin .eq {value(on)} {me.expr(on)} (.lit {CASE})) {me.body(find_case(chosen))} .nil) (.cons (.eval .unreachable) .nil))"
        else:
            code = me.body(block)
        texts[f] = (params, code)
        effects[f] = me.seen & {"r", "w"}
        order.append(f)

    one(name)
    return order, texts


def main():
    lean = prefix()
    body, text = piece(SOURCE.read_text())
    if "--slice" in sys.argv:
        return print(text)
    order, texts = translate(text, lean)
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


if __name__ == "__main__":
    try:
        main()
    except Refused as e:
        sys.exit(f"native_len: {e}")
