#!/bin/bash
# Run CPython 3.12.16's own test suite with leanPython.
#   ./test_cpython.sh [name ...]      e.g. ./test_cpython.sh test_dict test_asyncio.test_tasks
# Without names, every file. One line per file, outputs in $OUT, totals at the end.
#   CPYTHON  checkout of CPython 3.12.16 (default .lake/cpython-3.12.16, downloaded from GitHub if absent)
#            on macOS: the CPython 3.12.16 that is installed (PYTHON, default Homebrew's), which has the tests and their modules in C
#   JOBS     files at once (default: number of processors)
#   OUT      logs, and the folder with library and tests (default .lake/cpython-tests; one run at a time in each)
#   T        seconds for a file (default 600);  LIMIT  seconds for one test (default 20)
cd "$(dirname "$0")" || exit 1
ROOT=$PWD
export EXE=${EXE:-$ROOT/.lake/build/bin/leanPython} ROOT
CPYTHON=${CPYTHON:-$ROOT/.lake/cpython-3.12.16}
export OUT=${OUT:-$ROOT/.lake/cpython-tests}
if [ "$(uname)" = Darwin ]; then
  PYTHON=${PYTHON:-$(brew --prefix python@3.12)/bin/python3.12}
  TESTS=$("$PYTHON" -c 'import sys, sysconfig; print(sysconfig.get_path("stdlib")); sys.exit(sys.version_info[:3] != (3, 12, 16))') || { echo "no CPython 3.12.16: $PYTHON" >&2; exit 1; }
else
  TESTS=$CPYTHON/Lib
fi
if [ ! -d "$TESTS/test" ]; then
  mkdir -p "$CPYTHON" && curl -fsSL https://github.com/python/cpython/archive/refs/tags/v3.12.16.tar.gz |
    tar xz --strip-components=1 -C "$CPYTHON" || exit 1
fi
# Library and tests in one folder, as in CPython; the checkout gives only the tests, the rest is this repository's.
# Copies: some tests write there, or compare paths that a link would change.
export LIB=$OUT/library-with-tests
rm -rf "$LIB" && mkdir -p "$LIB" && cp -r PythonLib/cpython/. "$TESTS/test" "$LIB" && cp -r "$TESTS/idlelib/idle_test" "$LIB/idlelib" &&
  find "$LIB" -name __pycache__ -prune -exec rm -rf {} + || exit 1
# the modules in C that some tests need, compiled from the checkout
export MODS=$OUT/modules
if [ "$(uname)" = Darwin ]; then
  rm -rf "$MODS" && mkdir -p "$MODS" && (cd "$TESTS/lib-dynload" && cp *_test*.so _xxtest*.so xx*.so "$MODS") && bash tests/capi/missing.sh "$EXE" "$MODS"
else
  bash tests/capi/testmods.sh "$CPYTHON" "$EXE" "$MODS" > "$OUT/modules.txt" 2>&1
fi || echo "some test modules in C were not built: $OUT/modules.txt" >&2
NAMES=("$@")
if [ $# = 0 ]; then
  NAMES=($(cd "$TESTS/test" && ls -d test_*.py test_*/ | sed 's/\.py$//; s/\/$//'))
fi
one() {
  local log="$OUT/$1.txt" dir line
  local PRELOAD=; [ -f "$MODS/missing.so" ] && PRELOAD="env LD_PRELOAD=$MODS/missing.so"
  # after `timeout`: programs of the system do not hand this variable on
  [ -n "$PRELOAD" ] && [ "$(uname)" = Darwin ] && PRELOAD="env DYLD_INSERT_LIBRARIES=$MODS/missing.so"
  dir=$(mktemp -d); cd "$dir" || exit 1
  LEANPYTHON_LIB="$ROOT/PythonLib/src:$LIB:$MODS" timeout -k 5 "${T:-600}" $PRELOAD "$EXE" "$ROOT/tests/cpython/run.py" "$1" > "$log" 2>&1 < /dev/null
  local code=$?
  cd / && rm -rf "$dir"
  line=$(grep -a '^RESULT' "$log" | tail -1)
  echo "${line:-NONE $1 [$code] $(grep -av '^$' "$log" | tail -1 | cut -c1-140)}"
}
export -f one
printf '%s\n' "${NAMES[@]}" | xargs -P"${JOBS:-$(getconf _NPROCESSORS_ONLN)}" -I{} bash -c 'one {}' | tee "$OUT/summary.txt"
awk '/^RESULT/ { files++; run += $4; bad += $6 + $8; skip += $10; if ($6 + $8 == 0) clean++ }
     /^NONE/ { none++ }
     END { printf "%d files: %d clean, %d with failures, %d without a result; %d tests run, %d failed, %d skipped\n",
           files + none, clean, files - clean, none, run, bad, skip }' "$OUT/summary.txt"
