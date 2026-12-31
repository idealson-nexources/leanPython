#!/usr/bin/env python3
"""What `tools/native_len.py` refuses, and what it takes (`docs/native-length.md`).

    python3 tests/native/refused.py [-v]      # after `lake build LeanPython.VM.KernelC`, with Lean on the PATH

`REFUSED`: C that it must refuse, on the line where it stands. `TAKEN`: functions of integers that it takes; what the evaluator of `KernelC.lean` gives for them is compared with what `cc` makes of them."""
import importlib.util
import itertools
import pathlib
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
spec = importlib.util.spec_from_file_location("native_len", ROOT / "tools/native_len.py")
tool = importlib.util.module_from_spec(spec)
spec.loader.exec_module(tool)

# in `static int f(lean_object* o, int i, size_t n, uint8_t b)`, on one line; before `return 0;`
REFUSED = {
    "storage": ["static uint8_t seen = 0; if (seen == 0) { seen = 1; return 3; }", "static uint8_t seen; seen = 1;", "register int r = 1; return r;", "static _Thread_local int t; return t;", "extern int away; return away;", "return shared;",
                "shared = 1;", "return (int)(size_t)&shared;", "volatile int v = 1; return v;", "_Atomic(int) v = 1; return v;", "__attribute__((cleanup(end))) int v = 1;", "__attribute__((cleanup(end))) int v;", "_Alignas(16) int v; v = 1;"],
    "atomic": ["atomic_fetch_add_explicit(lean_get_rc_mt_addr(o), 1, memory_order_relaxed);", "atomic_exchange_explicit(lean_get_rc_mt_addr(o), 1, memory_order_relaxed);", "atomic_fetch_or_explicit(lean_get_rc_mt_addr(o), 1, memory_order_relaxed);",
               "atomic_fetch_sub_explicit(lean_get_rc_mt_addr(o), 1, memory_order_acq_rel);", "atomic_fetch_sub_explicit(lean_get_rc_mt_addr(o), 1, memory_order_seq_cst);", "atomic_fetch_sub(lean_get_rc_mt_addr(o), 1);",
               "atomic_fetch_sub_explicit((_Atomic(size_t)*)o, 1, memory_order_relaxed);", "atomic_fetch_sub_explicit((_Atomic(uint8_t)*)o, 1, memory_order_relaxed);", "atomic_store_explicit(lean_get_rc_mt_addr(o), 1, memory_order_relaxed);",
               "return atomic_load_explicit(lean_get_rc_mt_addr(o), memory_order_relaxed);", "return *lean_get_rc_mt_addr(o);", "*lean_get_rc_mt_addr(o) = 1;", "__sync_fetch_and_sub(&o->m_rc, 1);", "__atomic_fetch_sub(&o->m_rc, 1, __ATOMIC_RELAXED);"],
    "memory": ["return ((uint32_t*)o)[1];", "return ((uint8_t*)o)[1];", "return ((uint16_t*)o)[1];", "return (int)((size_t*)o)[1];", "return ((int*)o)[1];", "return lean_ctor_obj_cptr(o)[i] == o;", "return lean_ctor_obj_cptr(o)[n] == o;", "return lean_ctor_obj_cptr(o)[-1] == o;",
               "return 1[lean_ctor_obj_cptr(o)] == o;", "return *lean_ctor_obj_cptr(o) == o;", "return lean_ctor_obj_cptr(o) + 1 == 0;", "return *(int*)o;", "return (int)*(size_t*)o;", "return *&o->m_rc;", "return o->m_cs_sz;", "return (*o).m_rc;", "return lean_to_array(o)->m_capacity == n;",
               "return lean_to_ctor(o)->m_header.m_rc;", "return ((lean_closure_object*)o)->m_arity;", "lean_object c = *o; return c.m_rc;", "int a[2]; a[0] = 1; return a[0];", "int v = 1; int* p = &v; return *p;", "return o < (lean_object*)n;"],
    "types": ["return (int)(float)i;", "return (int)(long long)i;", "return (int)(short)i;", "return (char)i;", "unsigned long long v = n; return (int)v;", "return (int)(__int128)i;", "return i ? 1.5 > 1.0 : 0;", "union { int a; unsigned b; } u; u.a = i; return (int)u.b;", "enum { A } e = A; return e;"],
    "operators": ["return i << 1;", "return i * 2;", "return i / 2;", "return i % 2;", "return i ^ 1;", "return ~i;", "return +i;", "return -i;", "return i && b;", "return i || b;", "return (1, i);", "i++; return i;", "--i; return i;", "i += 1; return i;", "i -= 1; return i;", "n -= 1; return (int)n;", "o->m_rc += 1;", "o->m_rc |= 1;",
                  "return i ?: 1;", "int v, w; v = w = 1; return v;", "int v; if ((v = i)) return v;", "return !o;", "if (o) return 1;", "return n - 1 == 0;", "return (int)(i | 1);", "return sizeof(int);", "return _Alignof(int);", "return (int)__builtin_offsetof(lean_object, m_rc);"],
    "control": ["while (i) return 1;", "do { i = 0; } while (i);", "for (;;) return 1;", "switch (i) { case 1: return 1; }", "void* l = &&end_; goto *l; end_: ;", "__asm__(\"nop\");", "__attribute__((unused)) int v = 1; return v;"],
    "calls": ["return ((int (*)(int))n)(i);", "bool (*g)(lean_object*) = lean_is_st; return g(o);", "return lean_get_rc_mt_addr == 0;", "return f(o, i, n, b);", "return __builtin_popcount(i);", "return (int)__builtin_expect(i, b);", "lean_internal_panic_unreachable();", "return away_(i);", "__builtin_trap();"],
    "order": ["return down(o) - down(o);", "return down(o) + o->m_rc;", "return o->m_rc == down(o);", "two(down(o), o->m_rc);", "two(({ i = 1; i; }), i);", "o->m_rc -= down(o);", "return ({ i = 1; i; }) + i;"],
}
# two lines before `f`; the first has a function that `f` must not call
WITH = """int shared; int away_(int); static inline void end(int* p) { (void)p; } static inline int many(int i, ...) { return i; }
static inline int down(lean_object* o) { o->m_rc -= 1; return 1; } static inline void two(int a, int b) { if (a) if (b) return; }
"""
# the function itself: other text for its `case 12`, or around it
SLICE = {"a range of cases": ("case 12:", "case 12 ... 12:"), "a sum": ("case 12:", "case 10 + 2:"), "a value before the switch": ("_start:", "uint8_t w_ = 1; w_ = 2;\n_start:"), "a variable that stays": ("case 12:\n{", "case 12:\n{ static uint8_t seen; if (seen) return 0; seen = 1;")}
BEFORE = {"a word that is another": "#define lean_inc(x) ((void)0)", "another header": "#include \"other.h\"", "a line in two": "#define lean_dec(x) \\", "a pragma": "#pragma pack(1)"}

I, U, Z, B = "int", "unsigned int", "size_t", "uint8_t"
ENDS = {I: [0, 1, 2, -1, -2, 5, -5, 255, 256, 2**31 - 1, -2**31, -2**31 + 1], U: [0, 1, 255, 256, 2**31, 2**32 - 1], Z: [0, 1, 7, 2**31 - 1, 2**31, 2**32 - 1, 2**32, 2**63 - 1, 2**63, 2**64 - 1], B: [0, 1, 2, 127, 128, 255]}
# type, parameters, body; the pairs where C says nothing (an overflow, a shift too far) must have no result
TAKEN = [
    (I, (I,), "return a >> 1;", None), (I, (I,), "return -1 >> 1;", None), (I, (I,), "return a >> 31;", None), (I, (I,), "return -5 >> 1;", None), (I, (I, I), "return a >> b;", lambda a, b: 0 <= b < 32), (Z, (Z,), "return a >> 1;", None), (Z, (Z, U), "return a >> b;", lambda a, b: b < 64),
    (Z, (Z,), "return a << 1;", None), (Z, (Z, U), "return a << b;", lambda a, b: b < 64),
    (I, (I, I), "return a + b;", lambda a, b: -2**31 <= a + b < 2**31), (I, (I, I), "return a - b;", lambda a, b: -2**31 <= a - b < 2**31), (U, (U, U), "return a + b;", None), (I, (B, B), "return a + b;", None), (I, (B, B), "return a - b;", None),
    (I, (I, I), "return a & b;", None), (Z, (Z, Z), "return a & b;", None), (Z, (Z, Z), "return a | b;", None),
    *((I, (t, t), f"return a {op} b;", None) for t in (I, U, Z, B) for op in ("<", "<=", ">", ">=", "==", "!=")), (I, (I, Z), "return a < b;", None), (I, (B, I), "return a > b;", None), (I, (I, U), "return a <= b;", None),
    *((x, (y,), "return a;", None) for x in (I, U, Z, B, "bool", "long") for y in (I, U, Z, B)), (Z, (I,), "return (size_t)(unsigned)a;", None), (Z, (I,), "return (uint8_t)a;", None), (Z, (Z,), "return (size_t)(int)(uint8_t)a;", None), (I, (I,), "return !a;", None), (I, (B,), "return !!a;", None),
    (I, (I, I), "return a ? b : 7;", None), (I, (I, I), "if (a) return b; else return 3;", None), (I, (I, I), "if (a > b) { int c; c = a; a = b; b = c; } return b - 0;", None), (I, (I,), "int c = 1; if (a) goto out; c = 2; out: return c;", None),
    (I, (I,), "return ({ int c = a; if (c < 0) c = 0; c; });", None), (I, (I,), "return ({ int a_ = a; a = 5; a_; });", None), (Z, (I,), "return sizeof(void*);", None), (I, (I,), "return (int)__builtin_expect(a, 1);", None), (I, (I, I), "return less(a, b) == 1 ? less(b, a) : 9;", None),
    (I, (I,), "if (a == 2) __builtin_unreachable(); return a;", lambda a: a != 2),
]
LESS = "static inline int less(int a, int b) { return a < b; }\n"


def text(line):
    return f"#include <lean/lean.h>\n{WITH}static int f(lean_object* o, int i, size_t n, uint8_t b) {{\n{line}\nreturn 0;\n}}\n"


def refused(lean, what, c, at, **more):
    """`None`, or what is wrong."""
    try:
        tool.translate(c, lean, **more)
    except tool.Refused as e:
        if "-v" in sys.argv:
            print(f"{what}\n    {e}")
        return None if str(e).startswith(at) else f"{what}: refused elsewhere: {e}"
    except SystemExit as e:
        return f"{what}: this is no C: {str(e)[:300]}"
    return f"{what}: TAKEN"


def main():
    lean = tool.prefix()
    bad = []
    jobs = [(f"{kind}: {line}", text(line), "len.c:5:", {"name": "f", "case": False}) for kind, lines in REFUSED.items() for line in lines]
    jobs.append(("a function with `...`", text("return many(i, 1);"), "len.c:2:", {"name": "f", "case": False}))
    source = tool.SOURCE.read_text()
    whole = tool.piece(source)[1]
    for what, (old, new) in SLICE.items():
        if whole.count(old) != 1:
            bad.append(f"{what}: `{old}` is not there once")
        jobs.append((what, whole.replace(old, new), "len.c:", {}))
    with ThreadPoolExecutor(4) as pool:
        bad += filter(None, pool.map(lambda j: refused(lean, *j[:3], **j[3]), jobs))
    for what, line in BEFORE.items():
        try:
            tool.piece(source.replace("#include <lean/lean.h>\n", f"#include <lean/lean.h>\n{line}\n", 1))
            bad.append(f"{what}: TAKEN")
        except tool.Refused:
            pass
    print(f"refused: {len(jobs) + len(BEFORE)} pieces of C, {len(bad)} wrong")

    # what is taken: the evaluator beside the compiler
    checks, c_calls, count, nothing = [], [], 0, 0
    functions = "".join(f"static {t} f{k}({', '.join(f'{p} {n}' for p, n in zip(ps, 'ab'))}) {{ {body} }}\n" for k, (t, ps, body, _) in enumerate(TAKEN))
    try:
        found = list(ThreadPoolExecutor(4).map(lambda k: tool.translate("#include <lean/lean.h>\n" + LESS + functions, lean, f"f{k}", False), range(len(TAKEN))))
    except tool.Refused as e:
        sys.exit(f"refused, and should be taken: {e}\n{chr(10).join(bad)}")
    defs = []
    for k, ((t, ps, body, good), (order, texts)) in enumerate(zip(TAKEN, found)):
        defs += [f"namespace F{k}", *(f"def {g} : Nat := {i}" for i, g in enumerate(order)), *(f"def {g}.code : Fn := ⟨{texts[g][0]}, {texts[g][1]}⟩" for g in order),
                 f"def all : Nat → Option Fn := fun i => [{', '.join(g + '.code' for g in order)}][i]?", f"end F{k}"]
        for args in itertools.product(*(ENDS[p] for p in ps)):
            count += 1
            if good and not good(*args):
                nothing += 1
                c_calls.append('puts("none");')
            else:
                c_calls.append(f'printf("%lu\\n", (unsigned long)f{k}({", ".join(f"({p}){a % 2**64}ul" for p, a in zip(ps, args))}));')
            checks.append(f"  say (calls F{k}.all (fun _ _ _ => none) 3 {len(order) - 1} [{', '.join(f'.int {a % 2**64}#64' for a in args)}] fun _ _ => none)")
    with tempfile.TemporaryDirectory() as d:
        d = pathlib.Path(d)
        (d / "taken.c").write_text("#include <lean/lean.h>\n#include <stdio.h>\n" + LESS + functions + "int main(void) {\n" + "\n".join(c_calls) + "\nreturn 0; }\n")
        subprocess.run(["cc", "-O1", "-w", "-I", lean / "include", d / "taken.c", "-o", d / "taken", "-Wl,--unresolved-symbols=ignore-all"], check=True)
        want = subprocess.run([d / "taken"], capture_output=True, text=True, check=True).stdout.splitlines()
        blocks = [checks[i:i + 200] for i in range(0, len(checks), 200)]
        (d / "Taken.lean").write_text("import LeanPython.VM.KernelC\nset_option linter.all false\nopen LeanPython.VM.Kernel.C\n" + "\n".join(defs) + "\ndef say : Option (V × Mem) → IO Unit\n  | some (.int n, _) => IO.println n.toNat\n  | _ => IO.println \"none\"\n"
                                      + "\n".join("#eval show IO Unit from do\n" + "\n".join(b) for b in blocks) + "\n")
        done = subprocess.run(["lake", "env", "lean", d / "Taken.lean"], capture_output=True, text=True, cwd=ROOT)
        got = done.stdout.splitlines()
    wrong = [f"  {c}: {a} in C, {b} here" for a, b, c in zip(want, got, c_calls) if a != b]
    if done.returncode or len(got) != len(want):
        wrong.append((done.stdout[:1500] if done.returncode else "") + done.stderr[:500] + f" {len(got)} lines for {len(want)}")
    print(f"taken: {len(TAKEN)} functions, {count} calls, {nothing} of them where C says nothing: {len(wrong)} wrong")
    for l in bad + wrong[:20]:
        print(l)
    sys.exit(bool(bad or wrong))


if __name__ == "__main__":
    main()
