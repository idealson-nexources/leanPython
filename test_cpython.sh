#!/bin/bash
# Run CPython 3.12.16's own test suite with leanPython.
#   ./test_cpython.sh [name ...]      e.g. ./test_cpython.sh test_dict test_asyncio.test_tasks
# Without names, every file. One line per file, outputs in $OUT, totals at the end.
#   CPYTHON  checkout of CPython 3.12.16 (default .lake/cpython-3.12.16, downloaded from GitHub if absent)
#   JOBS     files at once (default: number of processors)
#   T        seconds for a file (default 600);  LIMIT  seconds for one test (default 20)
cd "$(dirname "$0")" || exit 1
ROOT=$PWD
export EXE=${EXE:-$ROOT/.lake/build/bin/leanPython} ROOT
CPYTHON=${CPYTHON:-$ROOT/.lake/cpython-3.12.16}
export OUT=${OUT:-$ROOT/.lake/cpython-tests}
if [ ! -d "$CPYTHON/Lib/test" ]; then
  mkdir -p "$CPYTHON" && curl -fsSL https://github.com/python/cpython/archive/refs/tags/v3.12.16.tar.gz |
    tar xz --strip-components=1 -C "$CPYTHON" || exit 1
fi
# only the tests: everything else must come from the interpreter
mkdir -p "$OUT/lib" && ln -sfn "$CPYTHON/Lib/test" "$OUT/lib/test"
NAMES=("$@")
if [ $# = 0 ]; then
  mapfile -t NAMES < <(cd "$CPYTHON/Lib/test" && ls -d test_*.py test_*/ | sed 's/\.py$//; s/\/$//')
fi
one() {
  local log="$OUT/$1.txt" dir line
  dir=$(mktemp -d); cd "$dir" || exit 1
  PYTHONPATH="$OUT/lib" timeout -k 5 "${T:-600}" "$EXE" "$ROOT/tests/cpython/run.py" "$1" > "$log" 2>&1 < /dev/null
  local code=$?
  cd / && rm -rf "$dir"
  line=$(grep -a '^RESULT' "$log" | tail -1)
  echo "${line:-NONE $1 [$code] $(grep -av '^$' "$log" | tail -1 | cut -c1-140)}"
}
export -f one
printf '%s\n' "${NAMES[@]}" | xargs -P"${JOBS:-$(nproc)}" -I{} bash -c 'one {}' | tee "$OUT/summary.txt"
awk '/^RESULT/ { files++; run += $4; bad += $6 + $8; skip += $10; if ($6 + $8 == 0) clean++ }
     /^NONE/ { none++ }
     END { printf "%d files: %d clean, %d with failures, %d without a result; %d tests run, %d failed, %d skipped\n",
           files + none, clean, files - clean, none, run, bad, skip }' "$OUT/summary.txt"
