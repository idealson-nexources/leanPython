#!/bin/bash
# embed.sh BUILD PREFIX: installs the binary of BUILD (where `lake build leanPython` and tools/libpython.py have run) under PREFIX,
# and links CPython's _testembed with its libpython; then EMBED=PREFIX for final.py
set -e
B=${1:?BUILD}; P=${2:?PREFIX}; W=${FINAL_WORK:-$(dirname "$(readlink -f "$0")")/../../.lake/final}
[ -e "$P" ] && { echo "$P exists already"; exit 1; }
env -u LEANPYTHON_LIB $B/.lake/build/bin/leanPython -m _dev install $P
C=$P/bin/python3.12-config; lib=$P/lib
[ -f $lib/libpython3.12.so.1.0 ] || { echo "no libpython in $lib: tools/libpython.py has not run in $B; without it the program would load the one of the system"; exit 1; }
[ $lib/libpython3.12.so.1.0 -nt $B/.lake/build/bin/leanPython ] || echo "libpython is not younger than the binary: was tools/libpython.py run after the build?"
# CPython's tests run in the directory of a build, which this file marks
printf build/lib.linux-x86_64-3.12 > $P/bin/pybuilddir.txt
mkdir -p $P/bin/Programs; O=$P/bin/Programs/_testembed.o
gcc -c -DPy_BUILD_CORE -DPLATLIBDIR='"lib"' -I$P/include/python3.12 -I$P/include/python3.12/internal $W/cpython/Programs/_testembed.c -o $O
gcc -o $P/bin/Programs/_testembed $O $($C --ldflags --embed) -Wl,-rpath,$lib -Wl,--allow-shlib-undefined -Wl,--unresolved-symbols=ignore-all
sha256sum $P/bin/python3.12 | cut -c1-16
ldd $P/bin/Programs/_testembed | grep -q "$lib/libpython3.12.so.1.0" || { echo "_testembed loads another libpython"; exit 1; }
