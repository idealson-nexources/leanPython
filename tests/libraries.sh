#!/bin/bash
# Programs run on a system without the libraries that some modules need (OpenSSL, SQLite, libffi, Tk, ncurses, readline, gdbm, uuid, crypt).
# The output is compared with that of a CPython 3.12.16 made without those modules.
# Usage: tests/libraries.sh [NAME ...]   (the programs of tests/libraries, all of them without a name)   EXE= chooses the interpreter
# The libraries are hidden for these programs only, in a mount namespace; where the system does not allow one, nothing is checked (status 77).
# `replaced` runs with LEANPYTHON_REPLACEMENTS=1: a small engine stands for SQLite, and is compared with the real one.
# To record an output: CPYTHON=python3.12 tests/libraries.sh -r [NAME ...], where CPYTHON is a build of CPython in its source folder.
cd "$(dirname "$0")/.." || exit 2
if [ -z "$LP_HIDDEN" ]; then
  unshare -rm true 2>/dev/null || { echo "tests/libraries.sh: skipped, the system does not allow a mount namespace"; exit 77; }
  LP_HIDDEN=1 exec unshare -rm "$BASH" "$PWD/tests/libraries.sh" "$@"
fi
record=; [ "$1" = -r ] && { record=1; shift; }
[ $# = 0 ] && set -- $(cd tests/libraries && ls *.py | sed 's/\.py$//')
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
# before anything is hidden
[ -n "$record" ] && for n; do [ "$n" = replaced ] && "$CPYTHON" tests/libraries/replaced.py > tests/libraries/replaced.out 2>&1; done
: > "$tmp/empty"
for f in $(ldconfig -p | sed -n 's/^\s*\(libgdbm\|libgdbm_compat\|libdb-[0-9.]*\|libtcl8[0-9.]*\|libtk8[0-9.]*\|libsqlite3\|libncursesw\?\|libpanelw\?\|libreadline\|libuuid\|libssl\|libcrypto\|libffi\|libcrypt\)\.so\S* .* => //p' | xargs -r -n1 readlink -f | sort -u); do
  mount --bind "$tmp/empty" "$f" || { echo "tests/libraries.sh: skipped, cannot hide $f"; exit 77; }
done
if [ -n "$record" ]; then
  # CPython without the modules themselves, as when it is built on such a system
  dir=$(dirname "$CPYTHON")/$(cat "$(dirname "$CPYTHON")/pybuilddir.txt") && mkdir "$tmp/dyn" && cp -a "$dir/." "$tmp/dyn/" || exit 2
  (cd "$tmp/dyn" && rm -f _crypt.* _ctypes.* _ctypes_test.* _curses.* _curses_panel.* _dbm.* _gdbm.* _hashlib.* _sqlite3.* _ssl.* _tkinter.* _uuid.* readline.*)
  mount --bind "$tmp/dyn" "$dir" || exit 2
fi
EXE=${EXE:-.lake/build/bin/leanPython}
bad=0
for n; do
  with=; [ "$n" = replaced ] && with=LEANPYTHON_REPLACEMENTS=1
  if [ -n "$record" ]; then [ -n "$with" ] || PYTHONDONTWRITEBYTECODE=1 "$CPYTHON" "tests/libraries/$n.py" > "tests/libraries/$n.out" 2>&1; continue; fi
  env -u LEANPYTHON_REPLACEMENTS -u LEANPYTHON_LIB LEAN_ABORT_ON_PANIC=1 PYTHONDONTWRITEBYTECODE=1 $with timeout 600 "$EXE" "tests/libraries/$n.py" > "$tmp/out" 2>&1 || echo "status $?" >> "$tmp/out"
  if cmp -s "$tmp/out" "tests/libraries/$n.out"; then echo "ok   $n"; else echo "FAIL $n"; diff "tests/libraries/$n.out" "$tmp/out" | head -40; bad=1; fi
done
exit $bad
