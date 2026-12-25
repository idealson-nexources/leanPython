#!/bin/bash
# missing.sh EXE DIR: DIR/missing.so, for the extension modules of DIR: functions of the C API that the interpreter EXE lacks, which raise NotImplementedError.
# To be loaded with LD_PRELOAD, DYLD_INSERT_LIBRARIES on macOS. DIR/missing.txt has their names. Only for tests.
exe=${1:?usage: missing.sh EXE DIR}; out=${2:?DIR}; tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
if [ "$(uname)" = Darwin ]; then
  # names have one more underscore there
  nm -gU "$exe" | awk '{ print $3 }' | sed 's/^_//' | sort -u > "$tmp/have"
  nm -gu "$out"/*-darwin.so | awk '{ print $NF }' | sed 's/^_//' | grep '^_\{0,1\}Py' | sort -u | comm -23 - "$tmp/have" > "$out/missing.txt"
  flags="-dynamiclib -Wl,-undefined,dynamic_lookup"
else
  nm -D --defined-only "$exe" | awk '{ print $3 }' | sort -u > "$tmp/have"
  nm -D --undefined-only "$out"/*-linux-gnu.so | awk '{ print $2 }' | grep '^_\?Py' | sort -u | comm -23 - "$tmp/have" > "$out/missing.txt"
  flags="-shared -fPIC"
fi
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
${CC:-gcc} $flags -w "$tmp/missing.c" -o "$out/missing.so"
