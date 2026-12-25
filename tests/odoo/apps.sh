#!/bin/bash
# apps.sh VENV [option of Odoo...]: the applications of apps.txt (or of the file APPS) with their demo data, in a new database apps_VENV
. "$(dirname "$0")/env.sh"; v=$1; shift; q "create database \"apps_$v\" template template0 encoding 'UTF8'" || exit 1
psql "apps_$v" -qc "create extension if not exists pg_trgm" # as Odoo does for a database that it creates itself
time env PYTHONHASHSEED=0 "$WORK/$v/bin/python" "$ODOO/odoo-bin" server -c "$WORK/odoo.conf" --data-dir="$WORK/data-$v" -d "apps_$v" -i "$(cat "${APPS:-$HERE/apps.txt}")" --with-demo --stop-after-init --no-http "$@" > "$WORK/apps-$v.log" 2>&1
echo "errors: $(grep -cE ' (ERROR|CRITICAL) ' "$WORK/apps-$v.log"); $(grep 'Registry loaded' "$WORK/apps-$v.log" | tail -1 | cut -d: -f4-)"
