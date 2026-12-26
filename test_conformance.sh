#!/bin/bash
# Run tests/conformance/*.py and compare stdout with the output recorded from CPython 3.12; each must also end with exit status 0,
# and Lean must not have gone on after a fault (a place outside an array, `panic!`): it would only write on stderr.
# Where macOS answers otherwise, NAME.darwin.out holds what CPython 3.12 says there; the programs of `only_linux` are about what macOS has not.
# Usage: ./test_conformance.sh [name ...]
cd "$(dirname "$0")" || exit 1
BIN="${LEANPYTHON:-.lake/build/bin/leanPython}"
# a panic of Lean only writes to stderr and goes on, often with the right result: here it stops the program
export LEAN_ABORT_ON_PANIC=1
# some programs look at the compiled files; what a child writes after a fork depends on what its parent had not written yet
unset PYTHONDONTWRITEBYTECODE PYTHONUNBUFFERED
# closed_descriptors: a number given to another file while a thread waits on it, where macOS closes the pair (CPython fails there too);
# first_descriptors: Lean's event loop stays on macOS, whose linker cannot take it out; sock_addresses: address families of Linux; memory_limit, memory_collect, memory_calls, memory_heap, memory_threads: RLIMIT_AS, which macOS refuses below what a process has at its start
only_linux=" sock_addresses memory_limit memory_collect memory_calls memory_heap memory_threads closed_descriptors first_descriptors "
want() { if [ "$(uname)" = Darwin ] && [ -f "tests/conformance/$1.darwin.out" ]; then echo "tests/conformance/$1.darwin.out"; else echo "tests/conformance/$1.out"; fi; }
export -f want
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
names=("$@")
if [ $# -eq 0 ]; then for f in tests/conformance/*.py; do n=$(basename "$f" .py)
  if [ "$(uname)" = Darwin ] && [[ $only_linux == *" $n "* ]]; then echo "SKIP  $n (Linux only)"; else names+=("$n"); fi; done; fi

run() {
  timeout 180 "$BIN" "tests/conformance/$1.py" > "$2/$1.got" 2> "$2/$1.err"; echo $? > "$2/$1.code"
  if [ "$(cat "$2/$1.code")" = 0 ] && ! grep -aqE '^(Error: index out of bounds|PANIC at )' "$2/$1.err" && diff -q "$(want "$1")" "$2/$1.got" > /dev/null; then echo ok > "$2/$1.res"; fi
}
export -f run
export BIN
printf '%s\n' "${names[@]}" | xargs -P "$(getconf _NPROCESSORS_ONLN)" -I{} bash -c 'run "$1" "$2"' _ {} "$TMP"

fail=0
# what the sources must not do
[ $# -gt 0 ] || python3 -I tests/reads.py || fail=1
[ $# -gt 0 ] || python3 -I tests/writes.py || fail=1
[ $# -gt 0 ] || python3 -I tests/cells.py || fail=1
[ $# -gt 0 ] || python3 -I tests/turns.py || fail=1
for n in "${names[@]}"; do
  if [ -f "$TMP/$n.res" ]; then echo "PASS  $n"; else
    fail=$((fail + 1))
    echo "FAIL  $n (exit status $(cat "$TMP/$n.code"))"
    diff "$(want "$n")" "$TMP/$n.got" | head -${LINES_SHOWN:-6} | sed 's/^/      /'
    tail -${LINES_SHOWN:-4} "$TMP/$n.err" | sed 's/^/      ! /'
  fi
done
echo "$((${#names[@]} - fail)) passed, $fail failed"
[ $fail -eq 0 ]
