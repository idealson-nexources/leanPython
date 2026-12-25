#!/bin/bash
# alone.sh TEST ...: tests of the pass again, alone, without a limit, with ours then CPython: `alone.sh test_math.MathTests.test_sumprod_stress`
# One line for each: status, seconds, last line. Results of `suite` are needed (FINAL_WORK, OUT, WT and PYTHON as for measure.sh).
# The sources are named to both as sysconfig's `abs_srcdir` and `srcdir`: test_tools.test_freeze copies them, and ours, installed without them, has no such folder.
H=$(dirname "$(readlink -f "$0")"); W=$(realpath -m "${FINAL_WORK:-$H/../../.lake/final}"); R=$(realpath "${WT:-$H/../..}"); O=$(realpath -m "${OUT:-$W/measure}"); C=${PYTHON:-$W/python/python}
B=$O/leanPython; K=$(sha256sum "$B" | cut -c1-16); M=$O/our/mods-$K; S=$O/our/suite-$K/Lib; mkdir -p "$O/alone"
[ -d "$M" ] && [ -d "$S" ] || { echo "run the step suite first"; exit 1; }
P="import sys, sysconfig, unittest; v = sysconfig.get_config_vars(); v['abs_srcdir'] = v['srcdir'] = '$W/cpython'; from test import support; support.use_resources = ['cpu', 'subprocess', 'urlfetch']; unittest.main(None, argv=['x', *sys.argv[1:]])"
for t; do for x in ours cpython; do
  w=$(mktemp -d); a=$(date +%s%N); l=$O/alone/$x-$t.txt
  if [ $x = ours ]; then e=(env "LEANPYTHON_CACHE=$O/our/cache-$K" LEAN_ABORT_ON_PANIC=1 "LEANPYTHON_LIB=$R/PythonLib/src:$R/PythonLib/cpython:$M:$S" "LD_PRELOAD=$M/missing.so" "$B"); else e=("$C"); fi
  (cd "$w" && timeout -k 9 "${T:-3600}" "${e[@]}" -c "$P" "test.$t") > "$l" 2>&1 < /dev/null; r=$?; rm -rf "$w"
  echo "$t $x status $r $(( n = ($(date +%s%N) - a) / 100000000, n / 10 )).$((n % 10)) s, load $(cut -d' ' -f1 /proc/loadavg): $(grep -v '^ *$' "$l" | tail -n 1)"
done; done
