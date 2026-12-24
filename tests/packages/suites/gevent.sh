#!/bin/bash
# gevent.sh PYTHON OUT: gevent's own tests, a process for each file. OUT/all gets a line for each: its name, the status, what unittest said.
# gevent.txt has the lines of CPython 3.12.13 (gevent 26.9.0); to make them again, run this with a CPython that has the packages of ../suites.txt.
export GEVENT_RESOLVER=thread; mkdir -p "$2"; o=$(realpath "$2"); p=$(realpath -s "$1"); ulimit -c 0
cd "$("$p" -c 'import gevent.tests as t; print(t.__path__[0])')" || exit 1
for f in test__*.py; do n=${f%.py}
  timeout -k 5 "${T:-300}" "$p" -m "gevent.tests.$n" > "$o/$n.txt" 2>&1 < /dev/null
  echo "$n $? $(sed -n 's/^\(Ran [0-9]* tests\{0,1\}\) in [0-9.]*s$/\1/p; /^OK\|^FAILED (/p' "$o/$n.txt" | tail -n 2 | xargs)"; done > "$o/all"
