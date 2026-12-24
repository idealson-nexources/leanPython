#!/bin/bash
# web.sh NAME VENV [PORT]: web.py on a copy of the database apps_FROM (default: the one made by VENV); answers in $WORK/web-NAME.json
. "$(dirname "$0")/env.sh"; f=${FROM:-$2}; copy "apps_$f" "$WORK/data-$f" "web_$1" "$WORK/data-web-$1"
exec python3 "$HERE/web.py" "$WORK/$2" "web_$1" "$WORK/data-web-$1" "${3:-8300}" "$WORK/web-$1"
