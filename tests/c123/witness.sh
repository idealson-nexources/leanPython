#!/bin/bash
# witness.sh NAME INTERPRETER RUN PROGRAM: one of formal-odoo's programs of tests/witness in a real Odoo shell, on a new copy of the snapshot (see pilot.sh for the
# environment). The outputs stay whole: comparing and judging them is not done here.
set -e; here=$(cd "$(dirname "$0")" && pwd); name=$1; exe=$2; run=$3; w=$(basename "$4" .py); out=$WORK/$name/witness/$run; id=$(echo "${name}_${run}_$w" | tr A-Z a-z); db=c123_$id
mkdir -p "$out" "$WORK/home-$name"
docker exec "$PG" psql -qU odoo postgres -c "drop database if exists \"$db\"" 2> /dev/null; until docker exec "$PG" psql -qU odoo postgres -c "create database \"$db\" template \"$SNAPSHOT\"" 2> "$out/$w.createdb"; do sleep 1; done
printf '[options]\naddons_path = %s\ndb_host = 127.0.0.1\ndb_port = %s\ndb_user = odoo\ndb_password = %s\ndata_dir = %s\nmax_cron_threads = 0\n' "$ODOO/addons" "$PORT" "$DB_PASSWORD" "$WORK/data-$id" > "$WORK/$id.conf"
s=$(date +%s); HOME_DIR=$WORK/home-$name INPUT=$4 "$here/run.sh" "$exe" "$out/$w" "$ODOO/odoo-bin" shell -c "$WORK/$id.conf" -d "$db" --no-http > /dev/null; echo $(($(date +%s) - s)) > "$out/$w.seconds"
docker exec "$PG" psql -qU odoo postgres -c "drop database \"$db\""
