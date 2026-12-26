#!/bin/bash
# Programs that embed the interpreter: tests/embed.sh CONFIG [static]
#   CONFIG  the python3.12-config of an installation (python -m _dev install, after tools/libpython.py)
#   static  link with libpython3.12.a
# With RECORD=1, write embed.out instead (with CPython's python3.12-config).
cd "$(dirname "$0")/embed" || exit 1
# embed.out was recorded so: otherwise what Python writes comes after what C writes, in CPython too
export PYTHONUNBUFFERED=1
CONFIG=${1:?python3.12-config}
lib=$("$CONFIG" --prefix)/lib tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
if [ "$2" = static ]; then
  [ "$(uname)" = Darwin ] && { echo "no static library on macOS"; exit 1; }
  # extension modules find the C API in the program
  libs="$("$CONFIG" --configdir)/libpython3.12.a -Wl,--export-dynamic-symbol=Py* -Wl,--export-dynamic-symbol=_Py* -Wl,--gc-sections -lpthread -ldl -lm"
else
  libs="$("$CONFIG" --ldflags --embed) -Wl,-rpath,$lib"
  [ "$(uname)" = Darwin ] || libs="$libs -Wl,--allow-shlib-undefined"
fi
gcc $("$CONFIG" --includes) embed.c -o "$tmp/embed" $libs || exit 1
run() { echo "== $*"; (cd /; "$tmp/embed" "$@") 2>&1; echo "= $?"; }
{
  run simple
  run threads
  run lives
  run audited
  for k in 1 2 3 4; do run seeded $k; done
  run seeded 1 thread
  run again
  for k in 0 1 2 3 4 5 6; do run before $k; done
  run names
  run places "$("$CONFIG" --prefix)" | sed '1s/ [^ ]*$//'
  run config -O -c 'import sys; print(sys.argv, sys.executable, sys.flags.optimize, sys.warnoptions); sys.exit(4)' a b
  run config -V
  run config -c 'print(6)'
  run config -c 'import warnings; warnings.warn("w")'
  run -c 'import sys, sqlite3; print(sys.argv[1:], sqlite3.connect(":memory:").execute("select 1 + 1").fetchall())' a
  run -c 'raise SystemExit("message")'
} | sed '/^Could not find platform/d; s/^Python 3.12.*/Python 3.12/; s/^darwin 1$/linux 1/' > "$tmp/out"
[ -n "$RECORD" ] && cp "$tmp/out" embed.out && exit
ls -la "$tmp/embed" | awk '{print $5 " bytes"}'; diff embed.out "$tmp/out" && echo "ok: embedding ${2:-shared}"
