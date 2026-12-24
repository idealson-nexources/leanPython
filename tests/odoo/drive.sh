#!/bin/bash
# drive.sh NAME VENV: drive.py (its first lines say what it does) on a copy of the database apps_FROM (default: the one made by VENV), dropped after.
# SAMPLES=1: samples of the machine code too, kept under NAME for tests/speed/samples.py. Results in $WORK/drive-NAME.*
. "$(dirname "$0")/env.sh"; f=${FROM:-$2}; d=$WORK/data-drive-$1; o=$WORK/drive-$1; copy "apps_$f" "$WORK/data-$f" "drive_$1" "$d"
p=("$WORK/$2/bin/python" "$HERE/drive.py" "$o" "drive_$1" "$d"); [ -n "$SAMPLES" ] && { unset SAMPLES; p=(python3 "$HERE/../speed/samples.py" run "$1" "${p[@]}"); }
PYTHONHASHSEED=0 "${p[@]}" > "$o.log" 2>&1; r=$?
q "drop database if exists \"drive_$1\""; [ -n "$1" ] && rm -rf "$WORK/data-drive-$1"
grep -E "^(ready|logged|phase|bundle|[0-9.]+ MB)|Traceback|^\w*Error| CRITICAL | ERROR " "$o.log" | head -40; sed -n '/^% of the samples/,$p' "$o.log"; exit $r
