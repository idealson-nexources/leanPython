# in `odoo-bin shell`: the first rendering of the editor's blocks, with and without collections, on a small heap then on a big one held by a module; no collection asked for
import gc, time, sys
def res(): return int(next(l for l in open("/proc/self/status") if l.startswith("VmRSS")).split()[1]) // 1024
def cold():
    for n in ("default", "assets", "stable", "templates", "groups"): env.transaction.invalidate_ormcache(n)
    env.registry._template_code__.clear(); env.invalidate_all()
def one(what, off):
    cold(); a = gc.get_stats(); n = getattr(env.cr, "sql_log_count", 0); (gc.disable if off else gc.enable)(); t = time.process_time(); w = time.time()
    r = env["ir.ui.view"].with_context(website_id=1, lang="en_US").render_public_asset("website.snippets", {})
    t = time.process_time() - t; w = time.time() - w; gc.enable(); b = gc.get_stats()
    print(f"RESULT {what:10} gc {'off' if off else 'on '} processor {t:6.2f} s wall {w:6.2f} s, {env.cr.sql_log_count - n} queries, collections {[y['collections'] - x['collections'] for x, y in zip(a, b)]}, {len(r)} letters, resident {res()} MB", flush=True)
print("RESULT", sys.version.split()[0]); one("warming up", False)
for k in range(10): one("small heap", False)
for k in range(5): one("small heap", True)
t = time.time(); keep = []; target = 1300 if sys.version.split()[0] == "3.12.16" else 700
while res() < target: keep.append([{"id": i, "name": str(i) * 3, "x": [i, (i, str(i))]} for i in range(20000)])
import types; m = types.ModuleType("keep"); sys.modules["keep"] = m; m.keep = keep; n = len(keep) * 20000; del keep
print(f"RESULT {n} records kept in a module, resident {res()} MB, in {time.time() - t:.0f} s", flush=True)
for k in range(10): one("big heap", False)
for k in range(5): one("big heap", True)
