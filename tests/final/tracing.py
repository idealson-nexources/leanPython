"""Code that sys.monitoring or sys.settrace follows: time before, while and after. Run it with both interpreters."""
import sys, time
def work():
    s = 0
    for i in range(30000):
        s += i
        s ^= 1
    return s
def imp():
    import importlib, json.decoder, ast
    ast.unparse(ast.parse(open(ast.__file__).read()))
def T(n, f):
    t = time.perf_counter(); f(); print(f"{n:22} {time.perf_counter()-t:.3f}", flush=True)
for name, f in ("loop", work), ("ast", imp):
    T(name, f); T(name, f)
    seen = set()
    M = sys.monitoring; M.use_tool_id(3, "t"); M.register_callback(3, M.events.LINE, lambda c, l: seen.add((c.co_filename, l))); M.set_events(3, M.events.LINE)
    T(name + " LINE", f); M.set_events(3, 0)
    M.register_callback(3, M.events.LINE, lambda c, l: M.DISABLE); M.set_events(3, M.events.LINE); M.restart_events()
    T(name + " LINE disable", f); T(name + " LINE disabled", f); M.set_events(3, 0); T(name + " after", f); M.free_tool_id(3)
    def tr(fr, e, a): return tr
    sys.settrace(tr); T(name + " settrace", f); sys.settrace(None); T(name + " after", f)
