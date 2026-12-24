#!/bin/bash
# threads.sh OUT INTERPRETER CPYTHON [NAME ...]: threads.py for each package, by both interpreters, one after the other, and the difference of what they print.
# SECONDS_EACH (default 60), THREADS (default 8). CPYTHON: a CPython 3.12 with venv. OUT/NAME.{ours,cpython}: the output; OUT/NAME.*.err: jobs done, memory.
h=$(dirname "$(readlink -f "$0")"); mkdir -p "$1"; o=$(realpath "$1"); declare -A exe=([ours]=$(realpath "$2") [cpython]=$3); shift 3; ulimit -c 0; unset PYTHONPATH LEANPYTHON_REPLACEMENTS LEANPYTHON_LIB
for w in cpython ours; do rm -rf "$o/env-$w"; "${exe[$w]}" -m venv "$o/env-$w" && "$o/env-$w/bin/python" -m pip install -q cryptography lxml pillow numpy orjson psycopg2-binary > "$o/pip-$w" 2>&1 || { echo "FAILED pip $w"; exit 1; }; done
for n in ${*:-cryptography lxml pillow numpy orjson psycopg2}; do
  for w in cpython ours; do c=("$o/env-$w/bin/python" -P "$h/threads.py" "$n" "${SECONDS_EACH:-60}" "${THREADS:-8}"); [ "$n" != psycopg2 ] || c=("$h/suites/psycopg2.sh" "${c[@]}")
    timeout -k 5 900 "${c[@]}" > "$o/$n.$w" 2> "$o/$n.$w.err" < /dev/null; echo "status $?" >> "$o/$n.$w"; done
  if d=$(diff "$o/$n.cpython" "$o/$n.ours"); then echo "ok        $n"; else echo "DIFFERENT $n"; echo "$d" | cut -c1-300 | head -20; fi
  for w in cpython ours; do echo "          $w: $(tail -n 1 "$o/$n.$w.err" | cut -c1-200)"; done; done
