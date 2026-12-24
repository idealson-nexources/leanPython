"""Compare two Odoo databases: tables, columns, row counts, then the content without what changes at each creation.
usage: dbcmp.py DB_A DB_B [table…]"""
import collections, os, sys
import psycopg2
A, B = sys.argv[1:3]; only = sys.argv[3:]
def con(d): return psycopg2.connect(host=os.environ.get("PGHOST", "127.0.0.1"), user=os.environ.get("PGUSER", "odoo"), password=os.environ.get("PGPASSWORD", "odoo"), dbname=d)
def q(c, s, *a):
    k = c.cursor(); k.execute(s, a); return k.fetchall()
ca, cb = con(A), con(B)
T = "select table_name, column_name, data_type from information_schema.columns c join information_schema.tables t using (table_schema, table_name) where table_schema='public' and table_type='BASE TABLE' order by 1,2"
ta, tb = collections.defaultdict(dict), collections.defaultdict(dict)
for t, c, d in q(ca, T): ta[t][c] = d
for t, c, d in q(cb, T): tb[t][c] = d
print("tables", len(ta), len(tb), "only A", sorted(set(ta) - set(tb)), "only B", sorted(set(tb) - set(ta)))
bad = [t for t in ta if t in tb and ta[t] != tb[t]]
print("tables whose columns differ:", bad)
dates = {"timestamp without time zone", "timestamp with time zone", "date"}
rows = same = 0; diffs = []
for t in sorted(set(ta) & set(tb)):
    if only and t not in only: continue
    cols = [c for c in ta[t] if ta[t][c] not in dates and c in tb[t]]
    n = [q(c, f'select count(*) from "{t}"')[0][0] for c in (ca, cb)]
    sel = ", ".join(f'"{c}"::text' for c in cols) or "1"
    ra, rb = (collections.Counter(q(c, f'select {sel} from "{t}"')) for c in (ca, cb))
    rows += n[0]; same += sum((ra & rb).values())
    if n[0] != n[1] or ra != rb:
        da, db = ra - rb, rb - ra
        # which columns make the difference, by id when there is one
        why = collections.Counter()
        if "id" in cols:
            i = cols.index("id"); xa = {r[i]: r for r in da}; xb = {r[i]: r for r in db}
            for k in set(xa) & set(xb):
                for c, u, v in zip(cols, xa[k], xb[k]):
                    if u != v: why[c] += 1
            why["(only one side)"] = len(set(xa) ^ set(xb))
        diffs.append((t, n, sum(da.values()), sum(db.values()), dict(+why)))
print(f"{rows} rows, {same} alike without dates; tables with a difference: {len(diffs)}")
for d in diffs: print(*d)
