#!/bin/bash
# evented.sh NAME VENV [MESSAGES [CONNECTIONS]]: evented.py (its first lines say what it does) on a copy of the database apps_FROM (default: the one made by VENV)
. "$(dirname "$0")/env.sh"; f=${FROM:-$2}; copy "apps_$f" "$WORK/data-$f" "ev_$1" "$WORK/data-ev-$1"
"$WORK/cpy/bin/python" "$HERE/evented.py" "$WORK/$2" "ev_$1" "$WORK/data-ev-$1" 8900 "$WORK/evented-$1" "${@:3}"; r=$?
q "drop database if exists \"ev_$1\""; rm -rf "$WORK/data-ev-$1"; exit $r
