"""Which Python code takes the time of a phase of drive.sh (run with STACKS=20), one interpreter against another; seconds of processor.

  stacks.py A B PHASE own|all|line [N]     by function: its own lines, all that it calls, or by line; A and B: names given to drive.sh
  stacks.py A B PHASE parts                by part of Odoo: each sample belongs to the function of PARTS that is nearest on the stack
"""
import collections, json, os, re, sys

PARTS = """Cursor.execute Environment.execute_query BaseModel._fetch_query BaseModel.fields_get BaseModel.search_fetch BaseModel.sorted Field.__get__ Field.get_description
IrUiView.apply_inheritance_specs IrUiView._combine IrUiView._get_combined_archs IrUiView._postprocess_view IrUiView._postprocess_tag_field IrUiView._postprocess_attributes
IrUiView._postprocess_on_change IrUiView._postprocess_access_rights Base.get_view Base.get_views IrFilters.get_filters Registry.get_field_trigger_tree DomainCondition.optimize
IrAccess._get_groups_with_access JsonRPCDispatcher._response IrQweb._preload_trees IrQweb._get_template IrQweb._compile_expr IrQweb._compile_expr_tokens IrQweb._compile_node
IrQweb._compile_directive_att IrQweb._generate_code_uncached IrQweb._render_iterall assert_valid_codeobj safe_eval safe_call compile dedent ormcache.lookup IrHttp._match""".split()
WORK = os.environ.get("WORK", os.path.expanduser("~/odoo-work")); ODOO = os.environ.get("ODOO", os.path.expanduser("~/odoo"))


def table(name, ph, kind):
    d = json.load(open(f"{WORK}/drive-{name}.stacks.json")); codes = d["codes"]; C = collections.Counter()
    short = lambda f: re.sub(r".*/(site-packages|python3.12|lib)/", "", f.removeprefix(ODOO + "/"))
    for p, line, s, v in d["stacks"]:
        if p != ph: continue
        if codes[s[0]][1] == "tick": s = s[1:]
        f = lambda i: (codes[i][1], short(codes[i][0]))
        if kind == "own": C[f(s[0])] += v
        elif kind == "line": C[(f"{codes[s[0]][1]}:{line}", short(codes[s[0]][0]))] += v
        elif kind == "all":
            for x in {f(i) for i in s}: C[x] += v
        else: C[(next((codes[i][1] for i in s if codes[i][1] in PARTS), "others"), "")] += v
    total = sum(v for p, _, _, v in d["stacks"] if p == ph) or 1; t = d["times"][str(ph)]
    return {k: v / total * t for k, v in C.items()}, t


if len(sys.argv) not in (5, 6) or sys.argv[4] not in ("own", "all", "line", "parts"): sys.exit(__doc__)
a, b, ph, kind = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4]; (x, tx), (y, ty) = table(a, ph, kind), table(b, ph, kind)
print(f"phase {ph}: {a} {tx:.1f} s, {b} {ty:.1f} s, {tx / ty:.1f} times")
for k, v in sorted(x.items(), key=lambda t: -t[1])[:int(sys.argv[5]) if len(sys.argv) > 5 else 30]:
    print(f"{v:7.2f} {100 * v / tx:5.1f} % {y.get(k, 0):7.2f} {f'{v / y[k]:6.1f} times' if k in y else '            '}  {k[0]}  {k[1]}")
