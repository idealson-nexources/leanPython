#!/bin/bash
# Compile the module of calls.c, run it with the interpreter and compare with what CPython 3.12 gave.
# run.sh [interpreter]; needs gcc and Python's headers (those of the interpreter, or in PYTHON_INCLUDE)
cd "$(dirname "$0")" && py=${1:-../../../.lake/build/bin/leanPython} && d=$(mktemp -d) || exit 1
trap 'rm -rf "$d"' EXIT
inc=${PYTHON_INCLUDE:-$($py -c "import sysconfig; print(sysconfig.get_path('include'))")}
gcc -shared -fPIC -O1 -w -I"$inc" -o "$d/calls.so" calls.c || exit 1
diff <($py calls.py "$d" 2>&1) calls.out && echo "C API: $(wc -l < calls.out) calls, no difference"
