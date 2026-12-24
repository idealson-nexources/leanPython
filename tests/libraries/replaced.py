"""Without the library of SQLite but with LEANPYTHON_REPLACEMENTS=1, a small engine stands for it. The output is that of the real SQLite;
what the engine does not support it refuses."""
import os
import sqlite3
import sys
import tempfile

import _sqlite3

ours = hasattr(sys.implementation, "_leanpython")
# the engine cannot be taken for SQLite
assert not ours or (sqlite3.sqlite_version == "0.0.0" and sqlite3.sqlite_version_info == (0, 0, 0) and "replacement" in _sqlite3.__doc__)
db = sqlite3.connect(":memory:")
print(db.execute("select sqlite_version()").fetchone() == (sqlite3.sqlite_version,))
for query in ("create table t (a integer primary key, b text, c)", "create index i on t (b)", "insert into t values (1, 'x', 2.5), (2, 'y', null)"):
    print(db.execute(query).rowcount)
db.executemany("insert into t (b, c) values (?, ?)", [("z", b"\0\1"), ("x", 7)])
db.commit()
for query in ("select * from t", "select b, count(*), sum(c) from t where c is not null group by b order by b", "select a from t where b = 'x' order by a desc limit 1",
              "update t set c = a * 2 where b = 'x'", "select a, c from t", "delete from t where a > 2", "select count(*), max(b) from t"):
    print(db.execute(query).fetchall())
try:
    db.execute("insert into t values (1, 'again', 0)")
except sqlite3.IntegrityError as e:
    print(e)
try:
    db.execute("select missing from t")
except sqlite3.OperationalError as e:
    print(e)
with tempfile.TemporaryDirectory() as d:
    path = os.path.join(d, "file.db")
    with sqlite3.connect(path) as disk:
        disk.execute("create table kept (k text, v)")
        disk.executemany("insert into kept values (?, ?)", [(str(i), i * i) for i in range(500)])
    disk.close()
    with open(path, "rb") as f:
        print(f.read(16))
    disk = sqlite3.connect(path)
    print(disk.execute("select count(*), sum(v), min(k), max(v) from kept").fetchall())
    disk.close()
import importlib.util
print(importlib.util.find_spec("_sqlite3").name)
if ours:
    for query in ("select * from t x join t y on x.a = y.a", "create view v as select a from t", "alter table t add column d"):
        try:
            db.execute(query)
        except sqlite3.NotSupportedError:
            continue
        print("not refused:", query)
