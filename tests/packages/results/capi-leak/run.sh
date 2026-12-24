#!/bin/bash
# run.sh CPYTHON INTERPRETER: compiles leak.c with CPython's headers and runs leak.py with both
h=$(dirname "$(readlink -f "$0")"); t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
gcc -shared -fPIC -O2 -I"$("$1" -c 'import sysconfig; print(sysconfig.get_path("include"))')" "$h/leak.c" -o "$t/leak.so" || exit 1
for e in "$1" "$2"; do echo "== $("$e" -VV)"; "$e" "$h/leak.py" "$t"; done
