"""Against the server that $PGDSN names, or one started here if PostgreSQL is installed."""
import datetime
import decimal
import glob
import os
import shutil
import subprocess
import sys
import tempfile
import uuid

import psycopg2
import psycopg2.extensions as ext
import psycopg2.extras

assert ext.adapt("a'b").getquoted() == b"'a''b'"
assert ext.parse_dsn("host=x port=1") == {"host": "x", "port": "1"}


def use(dsn):
    conn = psycopg2.connect(dsn)
    cur = conn.cursor()
    values = (1, 2.5, "é'\\日本", b"\0\xff", None, True, decimal.Decimal("1.20"), datetime.date(2026, 1, 2),
              datetime.datetime(2026, 1, 2, 3, 4, 5, 6), datetime.timedelta(days=1, seconds=2), [1, 2, None])
    cur.execute("SELECT %s, %s::float8, %s::text, %s, %s, %s, %s, %s, %s, %s, %s", values)
    row = cur.fetchone()
    assert (*row[:3], bytes(row[3]), *row[4:]) == values, row
    assert [d.name for d in cur.description][0] == "?column?" and cur.description[0].type_code == 23

    cur.execute("CREATE TEMP TABLE t (id serial PRIMARY KEY, n int, s text, j jsonb)")
    cur.executemany("INSERT INTO t (n, s) VALUES (%s, %s)", [(i, str(i)) for i in range(5)])
    psycopg2.extras.execute_values(cur, "INSERT INTO t (n, j) VALUES %s", [(9, psycopg2.extras.Json({"a": [1]}))])
    assert cur.rowcount == 1
    conn.commit()
    with conn, conn.cursor("named") as c:
        c.itersize = 2
        c.execute("SELECT n FROM t ORDER BY id")
        assert [r[0] for r in c] == [0, 1, 2, 3, 4, 9]
    with conn.cursor(cursor_factory=psycopg2.extras.RealDictCursor) as c:
        c.execute("SELECT n, j FROM t WHERE n = %(n)s", {"n": 9})
        assert c.fetchall() == [{"n": 9, "j": {"a": [1]}}]
    try:
        cur.execute("INSERT INTO t (id) VALUES (1)")
    except psycopg2.errors.UniqueViolation as e:
        assert e.pgcode == "23505" and e.diag.table_name == "t"
    else:
        raise AssertionError
    conn.rollback()

    import io
    cur.copy_expert("COPY t (n, s) FROM STDIN", io.StringIO("20\ttwenty\n21\t\\N\n"))
    out = io.StringIO()
    cur.copy_expert("COPY (SELECT n, s FROM t WHERE n >= 20 ORDER BY n) TO STDOUT", out)
    assert out.getvalue() == "20\ttwenty\n21\t\\N\n"
    psycopg2.extras.register_uuid()
    u = uuid.uuid4()
    cur.execute("SELECT %s", (u,))
    assert cur.fetchone() == (u,)
    large = conn.lobject(0, "wb")
    large.write(b"x" * 10000)
    oid = large.oid
    large.close()
    assert conn.lobject(oid, "rb").read() == b"x" * 10000
    conn.rollback()
    # values that are compared with those of CPython
    for q in ("1::int2", "9223372036854775807", "1.5::float4", "1e300::float8", "'nan'::float8", "1.10::numeric(5,2)", "'a'::char(3)", "'\\x00ff'::bytea", "true",
              "'2026-01-02'::date", "'10:11:12.5'::time", "'2026-01-02 03:04:05+02'::timestamptz at time zone 'utc'", "'1 day 2:03'::interval", "null",
              "array[1.5,null]::float8[]", "array[['a','b'],['c','d']]", "'{\"a\": [1, 2.5]}'::jsonb", "'[1,5)'::int4range", "'infinity'::float8", "'{}'::int[]", "'1,2'::text", "12::oid"):
        cur.execute("SELECT " + q)
        v = cur.fetchone()[0]
        print(q, type(v).__name__, bytes(v) if isinstance(v, memoryview) else repr(v), cur.description[0].type_code, cur.description[0].internal_size)
    for v in (1, -2**70, 1.5, float("inf"), True, None, "a'\\é%", b"\0'\\", (1, "a"), [1.5, None], [], decimal.Decimal("-1.50"), datetime.date(2026, 1, 2), datetime.time(1, 2, 3),
              datetime.datetime(2026, 1, 2, tzinfo=datetime.timezone.utc), datetime.timedelta(-1, 5), ext.AsIs("x"), psycopg2.Binary(b"z")):
        print(cur.mogrify("%s", (v,)))
    for q in ("SELEC", "SELECT 1/0", "SELECT * FROM nothing", "SELECT 'a'::int"):
        try:
            cur.execute(q)
        except psycopg2.Error as e:
            print(type(e).__name__, type(e).__mro__[1].__name__, e.pgcode, e.pgerror, e.diag.severity, e.diag.statement_position)
        conn.rollback()
    cur.execute("SELECT n, s FROM generate_series(1, 5) n, lateral (SELECT n / 2.0 AS s) q")
    print(cur.rowcount, cur.fetchone(), cur.fetchmany(2), cur.rownumber, cur.fetchall(), cur.statusmessage, conn.status, conn.encoding)
    conn.rollback()
    conn.set_session(autocommit=True)
    cur.execute("LISTEN c")
    cur.execute("NOTIFY c, 'hey'")
    conn.poll()
    assert conn.notifies[0].payload == "hey"
    conn.close()
    try:
        cur.execute("SELECT 1")
    except psycopg2.InterfaceError:
        pass
    else:
        raise AssertionError


dsn = os.environ.get("PGDSN")
if dsn:
    use(dsn)
    print("ok psycopg2")
    sys.exit()
found = sorted(glob.glob("/usr/lib/postgresql/*/bin") + glob.glob("/opt/homebrew/opt/postgresql@*/bin"))
if not found:
    sys.exit("PostgreSQL is not installed: give the address of a server in PGDSN")
place = tempfile.mkdtemp(dir="/tmp")
user = ["runuser", "-u", "postgres", "--"] if os.geteuid() == 0 else []
if user:
    shutil.chown(place, "postgres")
try:
    subprocess.run([*user, found[-1] + "/initdb", "-D", place + "/data", "-U", "test", "-A", "trust", "-E", "UTF8", "--no-locale"],
                   check=True, stdout=subprocess.DEVNULL, cwd="/")
    control = [*user, found[-1] + "/pg_ctl", "-D", place + "/data", "-w"]
    subprocess.run([*control, "-l", place + "/log", "-o", f"-k {place} -c listen_addresses=", "start"], check=True, stdout=subprocess.DEVNULL, cwd="/")
    try:
        use(f"host={place} user=test dbname=postgres")
    finally:
        subprocess.run([*control, "-m", "immediate", "stop"], stdout=subprocess.DEVNULL, cwd="/")
finally:
    shutil.rmtree(place)
print("ok psycopg2")
