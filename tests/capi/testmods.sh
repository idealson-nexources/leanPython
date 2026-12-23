#!/bin/bash
# Compile CPython's own test modules (_testcapi, _testmultiphase…), from the sources of a checkout, for the interpreter: testmods.sh CHECKOUT EXE DIR
# DIR gets the modules, and missing.so, to be loaded with LD_PRELOAD: functions of the C API that the interpreter lacks, which raise
# NotImplementedError there, so that one of them does not keep the module from loading. Only for tests; nothing of this is in the repository.
src=${1:?usage: testmods.sh CHECKOUT EXE DIR}; exe=${2:?EXE}; out=${3:?DIR}
mkdir -p "$out"; src=$(cd "$src" && pwd); out=$(cd "$out" && pwd); tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
conf=$("$exe" -c 'import sysconfig; print(sysconfig.get_config_h_filename())') || exit 1
mkdir "$tmp/conf" && cp "$conf" "$tmp/conf/pyconfig.h" || exit 1
cd "$src/Modules" || exit 1
suffix=cpython-312-x86_64-linux-gnu.so
build() {
  local name=$1; shift
  ${CC:-gcc} -shared -fPIC -O1 -w -DPy_BUILD_CORE_MODULE -I"$tmp/conf" -I../Include -I../Include/internal -I. "$@" -o "$out/$name.$suffix"
}
bad=0
build _testcapi _testcapimodule.c _testcapi/*.c || bad=1
for n in _testinternalcapi _testmultiphase _testsinglephase _testbuffer _testclinic _testimportmultiple xxlimited xxlimited_35 xxsubtype; do
  f=$n.c; [ -f "$f" ] || f=${n}module.c
  build $n $f || bad=1
done
build _ctypes_test _ctypes/_ctypes_test.c || bad=1
nm -D --defined-only "$exe" | awk '{ print $3 }' | sort -u > "$tmp/have"
nm -D --undefined-only "$out"/*.$suffix | awk '{ print $2 }' | grep '^_\?Py' | sort -u | comm -23 - "$tmp/have" > "$out/missing.txt"
{
  cat <<'C'
#define _GNU_SOURCE
#include <dlfcn.h>
static long miss(const char *n) {
    void **e = dlsym(RTLD_DEFAULT, "PyExc_NotImplementedError");
    void (*f)(void *, const char *) = dlsym(RTLD_DEFAULT, "PyErr_SetString");
    if (f && e) f(*e, n);
    return -1;
}
C
  while read -r n; do echo "long $n(void) { return miss(\"$n\"); }"; done < "$out/missing.txt"
} > "$tmp/missing.c"
${CC:-gcc} -shared -fPIC -w "$tmp/missing.c" -o "$out/missing.so" || bad=1
exit $bad
