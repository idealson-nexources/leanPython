#!/bin/bash
# again.sh: what fails only now and then, many times: threads that end (threads/, with late.so, which makes their end longer), then parts of the suite.
# The step `suite` of measure.sh comes first; WT, OUT, FINAL_WORK as for it. JOBS (3) at a time; TIMES multiplies the numbers (default 1). About 45 minutes.
# A line for each kind of result: how often, the status (0 is right, 124 did not end), what the suite said. The logs of what failed stay in $OUT/again.
H=$(dirname "$(readlink -f "$0")"); export S=$(realpath -m "${FINAL_WORK:-$H/../../.lake/final}") WT=$(realpath "${WT:-$H/../..}")
export O=$(realpath -m "${OUT:-$S/measure}"); export L=$O/again K=$(sha256sum "$O/leanPython" | cut -c1-16) H; J=${JOBS:-3}; T=${TIMES:-1}; M=$O/our/mods-$K
[ -d "$M" ] || { echo "run the step suite of measure.sh first" >&2; exit 1; }
mkdir -p "$L"; gcc -shared -fPIC -O1 "$H/threads/late.c" -o "$L/late.so" -ldl || exit 1; ulimit -c 0
one() { # one NUMBER COMMAND...
  local n=$1 d r; shift; d=$(mktemp -d); cd "$d" || exit 1
  "$@" > "$d/log" 2>&1; r=$?
  echo "$r $(grep -a '^RESULT' "$d/log" | sed 's/ [0-9.]*$//')"; [ $r = 0 ] || cp "$d/log" "$L/$(echo "$NAME" | tr ' /' '__').$n.txt"; cd /; rm -rf "$d"; }
export -f one
times() { export NAME=$1; local n=$(($2 * T)); shift 2; echo "$NAME:"; seq $n | xargs -P "$J" -I{} bash -c 'one "$@"' _ {} "$@" | sort | uniq -c; }
end() { times "$1 with late.so" 30 env LD_PRELOAD="$L/late.so" timeout 60 "$O/leanPython" "$H/threads/$1" 3 {}; }
part() { local n=$1; shift; times "$*" "$n" env LIMIT=200 LEANPYTHON_CACHE="$O/our/cache-$K" LEANPYTHON_LIB="$WT/PythonLib/src:$WT/PythonLib/cpython:$M:$S/ct" LD_PRELOAD="$M/missing.so" timeout 400 "$O/leanPython" "$WT/tests/cpython/run.py" "$@"; }
end ends.py; end ends2.py
part 100 test_multiprocessing_fork.test_manager WithManagerTestCondition
part 20 test_threading_local; part 20 test_queue; part 20 test_threading; part 10 test_concurrent_futures
for m in fork forkserver spawn; do for x in manager misc processes threads; do part 10 test_multiprocessing_$m.test_$x; done; done
part 10 test_multiprocessing_main_handling
