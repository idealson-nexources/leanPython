#!/bin/bash
# browser.sh NAME VENV [PORT]: browser.js on a copy of the database apps_FROM (default: the one made by VENV); needs node with playwright
. "$(dirname "$0")/env.sh"; f=${FROM:-$2}; d=br_$1; p=${3:-8500}; o=$WORK/browser-$1; copy "apps_$f" "$WORK/data-$f" "$d" "$WORK/data-$d"
env PYTHONHASHSEED=0 "$WORK/$2/bin/python" "$ODOO/odoo-bin" server -c "$WORK/odoo.conf" --data-dir="$WORK/data-$d" -d "$d" --db-filter="^$d\$" --max-cron-threads=0 --http-port=$p --gevent-port=$((p + 1)) $EXTRA > "$o.log" 2>&1 & s=$!
for i in $(seq 900); do curl -fs --noproxy '*' "http://127.0.0.1:$p/web/health" > /dev/null && break; kill -0 $s 2>/dev/null || { echo "the server did not start: $o.log"; exit 1; }; sleep 1; done
node "$HERE/browser.js" "http://127.0.0.1:$p" "$o"; c=$?; kill $s; wait $s; exit $c
