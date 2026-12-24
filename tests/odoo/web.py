#!/usr/bin/env python3
"""What a user does with the 34 applications, asked of the server over HTTP; the answers go to a file to be compared.

  web.py VENV DATABASE DATA_DIR PORT OUT      starts the server on the database, asks, stops it"""
import http.cookiejar, json, os, re, subprocess, sys, time, urllib.error, urllib.request
venv, db, data, port, out = sys.argv[1:]; HOME = os.path.expanduser("~"); ODOO = os.environ.get("ODOO", HOME + "/odoo"); WORK = os.environ.get("WORK", HOME + "/odoo-work"); base = f"http://127.0.0.1:{port}"
env = {k: v for k, v in os.environ.items() if not k.startswith(("PYTHON", "LEANPYTHON"))} | {"PYTHONHASHSEED": "0"}
log = open(out + ".log", "w")
srv = subprocess.Popen([venv + "/bin/python", ODOO + "/odoo-bin", "server", "-c", WORK + "/odoo.conf", "--data-dir=" + data, "-d", db, f"--db-filter=^{db}$", "--max-cron-threads=0",
    f"--http-port={port}", f"--gevent-port={int(port) + 1}", *os.environ.get("EXTRA", "").split()], stdout=log, stderr=log, stdin=subprocess.DEVNULL, env=env)
jar = http.cookiejar.CookieJar(); op = urllib.request.build_opener(urllib.request.HTTPCookieProcessor(jar)); res = {}; times = {}
def norm(s):
    s = re.sub(r"\d{4}-\d\d-\d\d[T ]\d\d:\d\d:\d\d(\.\d+)?", "@time", s); s = re.sub(r"(csrf_token|csrf|access_token|unique|session_info|registry_hash)([\"': =]+)[\"']?[\w.-]+", r"\1\2@", s)
    s = re.sub(r"/web/(assets|content|image)/[\w./%?=&;:-]*", "@asset", s); s = re.sub(rf"(:|%3A){port}\b", r"\1@port", s).replace(db, "@db"); return re.sub(r"\b[0-9a-f]{16,}\b", "@hex", s)
def get(path, data=None, kind=None):
    t = time.time(); r = urllib.request.Request(base + path, data=data, headers={"Content-Type": kind} if kind else {})
    try:
        with op.open(r, timeout=600) as f: b = f.read(); c, u, h = f.status, f.url, f.headers.get("Content-Type", "")
    except urllib.error.HTTPError as e: b = e.read(); c, u, h = e.code, e.url, e.headers.get("Content-Type", "")
    times[path + str(len(times))] = time.time() - t; return c, u, h, b
n = 0
def rpc(path, **params):
    global n; n += 1; c, _, _, b = get(path, json.dumps({"jsonrpc": "2.0", "id": n, "method": "call", "params": params}).encode(), "application/json")
    try: r = json.loads(b)
    except ValueError: return {"error": f"http {c}: {b[:200]!r}"}
    return r["result"] if "result" in r else {"error": r.get("error", {}).get("data", {}).get("name", "?") + ": " + str(r.get("error", {}).get("data", {}).get("message", r))[:300]}
kw = lambda model, method, *a, **k: rpc(f"/web/dataset/call_kw/{model}/{method}", model=model, method=method, args=list(a), kwargs=k)
bad = lambda r: isinstance(r, dict) and set(r) == {"error"}
try:
    t0 = time.time()
    while True:
        try: urllib.request.urlopen(base + "/web/health", timeout=5).read(); break
        except Exception:
            if srv.poll() is not None or time.time() - t0 > 900: sys.exit("the server did not start: " + out + ".log")
            time.sleep(0.5)
    res["login page"] = get("/web/login")[0]; print("ready in", round(time.time() - t0, 1), "s", flush=True)
    r = rpc("/web/session/authenticate", db=db, login="admin", password="wrong"); res["wrong password"] = r
    r = rpc("/web/session/authenticate", db=db, login="admin", password="admin"); res["login"] = r.get("username", r)
    c, u, _, b = get("/odoo"); res["web client"] = [c, u.replace(base, ""), b.count(b"<script")]
    m = re.search(rb'/web/assets/[^"]*web\.assets_web[^"]*\.js', b); js = get(m[0].decode()) if m else (0, "", "", b""); res["javascript"] = [js[0], len(js[3]) > 1_000_000]
    menus = kw("ir.ui.menu", "load_menus", False); res["menus"] = len(menus)
    if os.environ.get("ONLY") == "sale": raise StopIteration
    # each window of the menus: its views, then its first records, as the client asks for them
    acts = kw("ir.actions.act_window", "search_read", [], ["name", "res_model", "view_mode", "domain", "context"], order="id"); res["windows"] = len(acts); seen = set()
    for a in acts:
        modes = tuple(v for v in a["view_mode"].split(",") if v not in ("qweb",)); key = (a["res_model"], modes)
        if key in seen: continue
        seen.add(key); r = kw(a["res_model"], "get_views", views=[[False, v] for v in modes] + [[False, "search"]], options={"action_id": a["id"], "toolbar": True, "load_filters": True})
        res[f"views {a['res_model']} {','.join(modes)}"] = r if bad(r) else norm(json.dumps(r, sort_keys=True))
    for model in sorted({a["res_model"] for a in acts}):
        f = kw(model, "fields_get", attributes=["type", "store", "string"])
        if bad(f): res["fields " + model] = f; continue
        names = sorted(k for k, v in f.items() if v["type"] not in ("binary", "properties", "properties_definition") and not re.search(r"date|token|_uid|presence|im_status|last_|avatar|key", k))
        r = kw(model, "web_search_read", domain=[], specification={k: {} for k in names}, limit=20, order="id"); res["records " + model] = r if bad(r) else norm(json.dumps(r, sort_keys=True))
        g = [k for k in names if f[k].get("store") and f[k]["type"] in ("many2one", "selection", "boolean")][:2]
        for k in g: r = kw(model, "formatted_read_group", [], [k], ["__count"]); res[f"groups {model} {k}"] = r if bad(r) else norm(json.dumps(r, sort_keys=True))
    # documents
    reports = kw("ir.actions.report", "search_read", [["report_type", "=", "qweb-pdf"]], ["report_name", "model"], order="id"); res["reports"] = len(reports)
    for x in reports:
        ids = kw(x["model"], "search", [], limit=1) if x["model"] else []
        if bad(ids) or not ids: continue
        c, _, h, b = get(f"/report/html/{x['report_name']}/{ids[0]}"); res["html " + x["report_name"]] = [c, norm(b.decode(errors="replace"))]
    done = 0
    for x in reports:
        if x["model"] in ("sale.order", "account.move", "purchase.order", "stock.picking") and done < 6 and (ids := kw(x["model"], "search", [], limit=1)):
            c, _, h, b = get(f"/report/pdf/{x['report_name']}/{ids[0]}"); res["pdf " + x["report_name"]] = [c, h, b[:5].decode(errors="replace"), len(b) > 5000]; done += 1
    # the site, as a visitor
    jar.clear(); todo = ["/", "/shop", "/event", "/slides", "/jobs", "/contactus", "/web/login", "/sitemap.xml", "/robots.txt", "/nothing-here"]; got = set()
    while todo and len(got) < 60:
        p = todo.pop(0)
        if p in got: continue
        got.add(p); c, u, h, b = get(p); s = b.decode(errors="replace"); res["page " + p] = [c, norm(u.replace(base, "")), norm(re.sub(r"<script.*?</script>", "", s, flags=re.S))]
        todo += sorted(set(re.findall(r'href="(/(?:shop|event|slides|jobs|blog)/[^"#?]+)"', s)) - got)
except StopIteration: pass
try:  # a sale from beginning to end
    get("/web/login"); rpc("/web/session/authenticate", db=db, login="admin", password="admin")
    p = kw("res.partner", "search", [["is_company", "=", True]], limit=1, order="id"); q = kw("product.product", "search", [["sale_ok", "=", True], ["is_storable", "=", True], ["qty_available", ">", 20], ["tracking", "=", False]], limit=2, order="id")
    so = kw("sale.order", "create", {"partner_id": p[0], "order_line": [[0, 0, {"product_id": i, "product_uom_qty": 3}] for i in q]}); res["quotation"] = so if bad(so) else "ok"
    if not bad(so):
        for m in ("action_confirm",): r = kw("sale.order", m, [so]); res[m] = r if bad(r) else "ok"
        pick = kw("stock.picking", "search", [["sale_id", "=", so]]); r = kw("stock.picking", "write", pick, {"note": "x"}); r = kw("stock.picking", "action_assign", pick); res["delivery"] = [len(pick), r if bad(r) else "ok"]
        mv = kw("stock.move", "search", [["picking_id", "in", pick]]); [kw("stock.move", "write", [i], {"quantity": 3, "picked": True}) for i in mv]; r = kw("stock.picking", "button_validate", pick, context={"skip_sms": True, "skip_backorder": True}); res["validate"] = r if bad(r) else r.get("res_model", "?") if isinstance(r, dict) else r; res["validated"] = r if bad(r) else kw("stock.picking", "read", pick, ["state"])[0]["state"]
        w = kw("sale.advance.payment.inv", "create", {"advance_payment_method": "delivered", "sale_order_ids": [[6, 0, [so]]]}); r = kw("sale.advance.payment.inv", "create_invoices", [w]) if not bad(w) else w; res["invoice"] = r if bad(r) else "ok"
        inv = kw("sale.order", "read", [so], ["invoice_ids", "amount_total", "state", "invoice_status"])[0]; r = kw("account.move", "action_post", inv["invoice_ids"]); mv = kw("account.move", "read", inv["invoice_ids"], ["state", "amount_total", "amount_residual"])
        res["order"] = [inv["amount_total"], inv["state"], inv["invoice_status"]]; res["posted"] = r if bad(r) else [{k: v for k, v in x.items() if k != "id"} for x in mv]
        c, _, h, b = get(f"/report/pdf/account.report_invoice/{inv['invoice_ids'][0]}") if inv["invoice_ids"] else (0, "", "", b""); res["invoice pdf"] = [c, h, b[:4].decode(errors="replace")]
finally:
    srv.terminate()
    try: srv.wait(60)
    except subprocess.TimeoutExpired: srv.kill()
    json.dump({"answers": res, "times": times}, open(out + ".json", "w"), indent=1)
e = {k: v for k, v in res.items() if bad(v) or isinstance(v, list) and v and isinstance(v[0], int) and v[0] >= 500}
print(len(res), "answers in", round(sum(times.values()), 1), "s,", len(e), "errors"); [print("  ", k, str(v)[:200]) for k, v in list(e.items())[:25]]
