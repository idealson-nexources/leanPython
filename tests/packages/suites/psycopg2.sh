#!/bin/bash
# psycopg2.sh PYTHON [ARGUMENT ...]: psycopg2's own tests, from the folder of its sources, with a PostgreSQL server started for them (setup.sh packages installs it);
# with arguments, PYTHON runs these instead
b=$(ls -d /usr/lib/postgresql/*/bin | tail -n 1); d=$(mktemp -d /tmp/pgXXXXXX); u=(); if [ "$UID" = 0 ]; then u=(runuser -u postgres --); chown postgres "$d"; fi
pg() { (cd / && "${u[@]}" "$b/$1" "${@:2}" > /dev/null); }
trap 'pg pg_ctl -D "$d/data" -w -m immediate stop; rm -rf "$d"' EXIT
pg initdb -D "$d/data" -U test -A trust -E UTF8 --no-locale && pg pg_ctl -D "$d/data" -w -l "$d/log" -o "-k $d -c listen_addresses= -c max_prepared_transactions=10" start &&
  pg createdb -h "$d" -U test psycopg2_test && pg psql -h "$d" -U test -c "create extension hstore" psycopg2_test || exit 1
p=$1; shift; [ $# != 0 ] || set -- -c "import tests; tests.unittest.main(defaultTest='tests.test_suite')" -v
PSYCOPG2_TESTDB_HOST=$d PSYCOPG2_TESTDB_USER=test "$p" "$@"
