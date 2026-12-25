#!/bin/bash
# pilot.sh NAME INTERPRETER RUN: the common corpus, each isolated case in a process of its own, then the six cases in a real Odoo shell, on a new copy of one snapshot.
# In the environment: WORK (results, empty homes), CORPUS (corpus-v1), SITE (packages), ODOO (checkout), PG (container), SNAPSHOT (database with `base`), DB_PASSWORD, PORT.
set -e; here=$(cd "$(dirname "$0")" && pwd); name=$1; exe=$2; run=$3; out=$WORK/$name/pilot/$run; db=c123_$(echo "${name}_$run" | tr A-Z a-z)
mkdir -p "$out" "$WORK/home-$name"; export HOME_DIR=$WORK/home-$name MARK=C123-DONE; rm -f "$out"/*
for c in D1 D2 B1 B2; do SITE= "$here/run.sh" "$exe" "$out/$c" "$CORPUS/run_isolated.py" $c > /dev/null; done
docker exec "$PG" psql -qU odoo postgres -c "drop database if exists \"$db\"" -c "create database \"$db\" template \"$SNAPSHOT\"" 2> "$out/createdb.txt"
printf '[options]\naddons_path = %s\ndb_host = 127.0.0.1\ndb_port = %s\ndb_user = odoo\ndb_password = %s\ndata_dir = %s\nmax_cron_threads = 0\n' "$ODOO/addons" "$PORT" "$DB_PASSWORD" "$WORK/data-$name-$run" > "$WORK/$name-$run.conf"
INPUT=$CORPUS/run_odoo.py CASES="D1 D2 B1 B2 R1 R2" "$here/run.sh" "$exe" "$out/odoo" "$ODOO/odoo-bin" shell -c "$WORK/$name-$run.conf" -d "$db" --no-http > /dev/null
