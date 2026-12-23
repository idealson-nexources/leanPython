#!/bin/bash
# leanSpec module import coverage test.
# Attempts to import each leanSpec source module through the LeanPython interpreter.
# Reports PASS / XFAIL (expected failure) / FAIL (unexpected).
#
# Usage: ./test_leanspec_imports.sh

set -euo pipefail

EXE=".lake/build/bin/leanPython"
export LEANPYTHON_REPLACEMENTS=1  # leanSpec runs without the packages it depends on
SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
SRC="$SCRIPT_DIR/references/leanSpec/src"

if [ ! -f "$EXE" ]; then
  echo "error: $EXE not found — run 'lake build' first"
  exit 1
fi

PASS=0
FAIL=0
XFAIL=0
FAILURES=""

# Expected failures. Importing one of these modules first runs into a circular import inside
# leanSpec itself, and fails the same way under CPython.
xfail_reason() {
  case "$1" in
    lean_spec.subspecs.xmss.*) echo "circular import in leanSpec (same in CPython)" ;;
    *) echo "" ;;
  esac
}

# --- Test runner ---

MAIN_PY="$SRC/_leanpython_import_test.py"
cleanup() { rm -f "$MAIN_PY"; }
trap cleanup EXIT

try_import() {
  local mod="$1"

  cat > "$MAIN_PY" << PYEOF
import $mod
PYEOF

  local output
  output=$(timeout 30 "$EXE" "$MAIN_PY" 2>&1) || true

  if [ -z "$output" ]; then
    return 0  # success (no output = no error)
  else
    echo "$output"
    return 1
  fi
}

echo "=== LeanPython leanSpec import coverage ==="
echo ""

# Collect all modules
MODULES=$(find "$SRC/lean_spec" -name "*.py" -not -name "__init__.py" -not -path "*__pycache__*" \
  | sed "s|$SRC/||; s|/|.|g; s|\.py$||" | sort)

for mod in $MODULES; do
  xfail_reason="$(xfail_reason "$mod")"

  output=$(try_import "$mod" 2>&1) && ok=true || ok=false

  if $ok; then
    if [ -n "$xfail_reason" ]; then
      # Unexpectedly passed — still good, report as PASS
      printf "  PASS  %-60s (was xfail: %s)\n" "$mod" "$xfail_reason"
    else
      printf "  PASS  %s\n" "$mod"
    fi
    PASS=$((PASS + 1))
  else
    if [ -n "$xfail_reason" ]; then
      printf "  XFAIL %-60s [%s]\n" "$mod" "$xfail_reason"
      XFAIL=$((XFAIL + 1))
    else
      printf "  FAIL  %s\n" "$mod"
      FAILURES="$FAILURES\n  $mod: $(echo "$output" | head -1)"
      FAIL=$((FAIL + 1))
    fi
  fi
done

echo ""
echo "Results: $PASS pass, $FAIL fail, $XFAIL xfail (expected)"

if [ $FAIL -gt 0 ]; then
  echo ""
  echo "Unexpected failures:"
  printf "$FAILURES\n"
  exit 1
fi

exit 0
