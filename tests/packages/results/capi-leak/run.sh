#!/bin/bash
# run.sh CPYTHON INTERPRETER: compiles leak.c and leak2.c with CPython's headers and runs leak.py and leak2.py with both
h=$(dirname "$(readlink -f "$0")"); t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
for x in leak leak2; do gcc -shared -fPIC -O2 -I"$("$1" -c 'import sysconfig; print(sysconfig.get_path("include"))')" "$h/$x.c" -o "$t/$x.so" -w || exit 1; done
for e in "$1" "$2"; do echo "== $("$e" -VV)"; "$e" "$h/leak.py" "$t"; "$e" "$h/leak2.py" "$t"; done
