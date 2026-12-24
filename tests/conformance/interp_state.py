# a new interpreter begins like the main one: the same names with the same values in the modules written in C, and the same settings
import ast
import os
import tempfile
import _xxsubinterpreters as interps

code = r'''
import re, sys, importlib

def show(v, deep=0):
    if v is None or type(v) in (int, str, bytes, float, bool):
        return re.sub(r"0x[0-9a-f]+", "@", repr(v))[:300]
    if type(v) in (list, tuple) and deep < 3:
        return type(v).__name__ + str([show(x, deep + 1) for x in v])
    if type(v) in (set, frozenset, dict) and deep < 3:
        return type(v).__name__ + str(sorted((show(k, 3), show(v[k], 3) if type(v) is dict else 0) for k in v))
    return type(v).__name__ + " " + re.sub(r"0x[0-9a-f]+", "@", object.__repr__(v))

SKIP = {"sys.modules", "sys.argv", "sys.orig_argv", "sys.path", "sys.path_importer_cache", "sys.flags", "posix.environ", "_datetime.datetime_CAPI", "_socket.CAPI", "_curses._C_API"}
state = {}
refused = []
for name in sorted(sys.builtin_module_names):
    if name.startswith("_test") or name.startswith("_xx"):
        continue
    try:
        module = importlib.import_module(name)
    except (ImportError, AttributeError):  # CPython refuses some of them there
        refused.append(name)
        continue
    for k, v in list(vars(module).items()):
        if k not in ("__loader__", "__spec__", "__builtins__", "__warningregistry__") and f"{name}.{k}" not in SKIP:
            state[f"{name}.{k}"] = show(v)
import warnings, gc, codecs, csv, socket, decimal, sqlite3, _asyncio
for text in """sys.getrecursionlimit() sys.get_int_max_str_digits() sys.getdlopenflags() sys.gettrace() sys.getprofile() sys.get_asyncgen_hooks()
sys.get_coroutine_origin_tracking_depth() sys.monitoring.get_tool(1) sys.monitoring.get_events(1) sys.stdout.encoding sys.stdout.errors sys.stderr.errors gc.isenabled() gc.get_threshold()
gc.get_debug() gc.callbacks csv.field_size_limit() csv.list_dialects() socket.getdefaulttimeout() decimal.getcontext().prec decimal.getcontext().Emax decimal.getcontext().rounding len(sqlite3.adapters)
sorted(sqlite3.converters) codecs.lookup("latin-1").name codecs.lookup_error("namereplace")(UnicodeEncodeError("ascii","\u00e9",0,1,"")) warnings.filters
warnings._onceregistry warnings.defaultaction _asyncio._scheduled_tasks.__len__() _asyncio._eager_tasks""".split():
    state["? " + text] = show(eval(text))
for f in (warnings.simplefilter, warnings.filterwarnings):
    f("ignore")
'''

main = {}
exec(code, main)
with tempfile.TemporaryDirectory() as d:
    path = os.path.join(d, "state")
    new = interps.create()
    interps.run_string(new, code + "\nwith open(path, 'w', encoding='utf-8') as f: f.write(repr((state, refused)))", {"path": path})
    interps.destroy(new)
    with open(path, encoding="utf-8") as f:
        state, refused = ast.literal_eval(f.read())
print(len(state) > 500)
for k in sorted(state.keys() | main["state"].keys()):
    if k.split(".")[0] not in refused and state.get(k) != main["state"].get(k):
        print(k, main["state"].get(k), "->", state.get(k))
