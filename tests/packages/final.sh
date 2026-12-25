#!/bin/bash
# final.sh [STEP ...]: the final measure of packages, for the commit that the worktree WT is at. setup.sh and tests/build.sh come first; README.md says the rest.
# Steps, by default all, in this order:   pip tools many suites sources threads servers leaks results
#   N="lxml pillow"          only these names, for all steps but `pip`, `tools` and `results`; `many`, numpy and pandas go on where they stopped
#   WT, BUILD, FINAL_WORK, JOBS (default 3)   as for tests/final/measure.sh;  OUT (default FINAL_WORK/packages), RESULTS (default tests/packages/results)
H=$(dirname "$(readlink -f "$0")"); R=$(realpath "${WT:-$H/../..}"); W=$(realpath -m "${FINAL_WORK:-$H/../../.lake/final}"); B=$(realpath "${BUILD:-$R}")
O=$(realpath -m "${OUT:-$W/packages}"); D=$(realpath -m "${RESULTS:-$H/results}"); J=${JOBS:-3}; BIN=$O/leanPython; mkdir -p "$O" "$D"
unset OUT VIRTUAL_ENV PYTHONPATH PYTHONHOME LEANPYTHON_LIB LEANPYTHON_REPLACEMENTS; ulimit -c 0
export LEANPYTHON_CACHE=$O/cache LEAN_ABORT_ON_PANIC=1 PIP_DISABLE_PIP_VERSION_CHECK=1 PIP_NO_INPUT=1 TMPDIR=${TMPDIR:-/tmp}  # not under /root: PostgreSQL runs as another user
export PATH=$PATH:$HOME/.cargo/bin
say() { echo "== $(date -u +%H:%M:%S) $* (load $(cut -d' ' -f1 /proc/loadavg), $(df --output=avail -BM "$O" | tail -1 | xargs) free)" | tee -a "$D/steps.txt"; }
stop() { echo "STOPPED: $*" | tee -a "$D/steps.txt" >&2; exit 1; }
[ -z "$(git -C "$R" status --porcelain -- ':!tests/final/results' ':!tests/packages/results' ':!tests/odoo/results')" ] || stop "$R is not clean: a result belongs to a commit"
if [ ! -f "$BIN" ]; then cp -p "$B/.lake/build/bin/leanPython" "$BIN" || stop "no binary in $B: tests/build.sh"; fi
cmp "$BIN" "$B/.lake/build/bin/leanPython" || stop "$B holds another binary than the one measured in $O"
{ git -C "$R" log -1 --format='%H %cd %s' --date=iso; sha256sum "$BIN" | cut -d' ' -f1; . /etc/os-release; echo "$PRETTY_NAME, $(uname -r), $(getconf _NPROCESSORS_ONLN) processors, $(free -h | awk '/^Mem/{print $2}')"; } > "$D/about.txt"
# suite NAME: a new environment with what suites.txt says, then the package's own tests; one line in suites.txt of the results
suite() { local n=$1 v=$O/v/$1 s=$SECONDS log=$D/suite-$1.txt line req want site r
  line=$(grep "^$n |" "$H/suites.txt") || { echo "unknown suite $n"; return 1; }; req=$(cut -d'|' -f3 <<< "$line") want=$(cut -d'|' -f4- <<< "$line")
  rm -rf "$v"; { "$BIN" -m venv "$v" && "$v/bin/python" -m pip install -q $req; } > "$O/suite-$n.pip" 2>&1 || { echo "FAILED $n: pip: $(tail -n 1 "$O/suite-$n.pip")" | tee -a "$D/suites.txt"; return 1; }
  site=$v/lib/python3.12/site-packages; local py=$v/bin/python src=$W/src/$n run=(setsid -w timeout -k 5 "${T:-5400}")
  [ -z "$(cut -d'|' -f2 <<< "$line" | xargs)" ] || [ -d "$src" ] || stop "no $src: setup.sh sources"
  case $n in
    multidict) (cd "$src" && "${run[@]}" "$py" -m pytest -q -p no:cacheprovider -o addopts= tests --tb=short $(printf -- '--ignore=tests/test_%s.py ' mypy callgrind_driver multidict_benchmarks views_benchmarks watched_benchmarks leaks)) ;;
    greenlet) (cd "$site" && "${run[@]}" "$py" -m unittest discover -v -s greenlet/tests -t .) ;;
    cffi) (cd "$src" && "${run[@]}" "$py" -m pytest -q -p no:cacheprovider src/c/test_c.py testing/cffi0 testing/cffi1) ;;
    lxml) rm -rf "$O/lxml"; cp -r "$src" "$O/lxml"; (cd "$site" && cp --parents $(find lxml -name '*.so') "$O/lxml/src"); (cd "$O/lxml" && "${run[@]}" "$py" test.py) ;;
    pillow) (cd "$src" && "${run[@]}" "$py" -m pytest -q -p no:cacheprovider Tests) ;;
    psycopg2) (cd "$src" && "${run[@]}" "$H/suites/psycopg2.sh" "$py") ;;
    gevent) "$H/suites/gevent.sh" "$py" "$O/suite-$n"; diff "$H/suites/$n.txt" "$O/suite-$n/all"; echo "$(comm -12 <(sort "$H/suites/$n.txt") <(sort "$O/suite-$n/all") | wc -l) files of $(grep -c . "$H/suites/$n.txt") as CPython" ;;
    cryptography) python3 "$H/suite.py" "$H/suites/$n.txt" "$O/suite-$n" "$py" "$src" --jobs "$J" ;;
    numpy|pandas) python3 "$H/suite.py" "$H/suites/$n.txt" "$O/suite-$n" "$py" "$site" --jobs "$J" ;;
  esac > "$log" 2>&1 < /dev/null; r=$?
  echo "$n status $r $((SECONDS - s)) s: $(grep -v '^ *$' "$log" | tail -n 1 | cut -c1-200)   expected:$want" | tee -a "$D/suites.txt"; [ ! -f "$O/suite-$n/all" ] || cp "$O/suite-$n/all" "$D/suite-$n.all"; rm -rf "$v" "$O/lxml"; }
for s in ${*:-pip tools many suites sources threads servers leaks results}; do say "$s"; case $s in
  pip) EXE=$BIN D=$O/pip "$H/pip.sh" | tee "$D/pip.txt" ;;
  tools) EXE=$BIN OUT=$O/tools "$H/../packages.sh" $(sed -n 's/^t_\([a-z_]*\)().*/\1/p' "$H/../packages.sh") | tee "$D/tools.txt" ;;
  many) (ulimit -v 60000000; python3 "$H/many.py" "$O/many" "$BIN" "$W/cpython-env/bin/python" --jobs "$J" $N) | tee -a "$O/many.log" | grep -v ' ok '; cp "$O/many/results" "$D/many.txt"
    python3 "$H/table.py" "$D/many.txt" "$(git -C "$R" log -1 --format=%h)" > "$D/PACKAGES.md"; cut -f2 "$D/many.txt" | sort | uniq -c ;;
  suites) (ulimit -v 60000000; for n in ${N:-$(sed -n 's/^\([a-z][^ |]*\) |.*/\1/p' "$H/suites.txt")}; do suite "$n"; done) ;;
  sources) # with SUITE=1 the packages that matrix.txt gives a command for run their own tests too; an environment goes once its line is written
    export CARGO_BUILD_JOBS=$J MAKEFLAGS=-j$J PIP_NO_CACHE_DIR=1
    for n in ${N:-$(sed -n 's/^\([a-z][^ |]*\) *|.*/\1/p' "$H/matrix.txt")}; do EXE=$BIN OUT=$O/sources T=${T:-5400} "$H/../packages.sh" "$n" | tee -a "$D/sources.txt"; rm -rf "$O/sources/$n"; done ;;
  threads) rm -rf "$O/threads"; "$H/threads.sh" "$O/threads" "$BIN" "$W/cpython-env/bin/python" $N 2>&1 | tee "$D/threads.txt"; rm -rf "$O"/threads/env-* ;;
  servers) rm -rf "$O/servers"; "$W/cpython-env/bin/python" "$H/servers.py" "$O/servers" "$BIN" "$W/cpython-env/bin/python" $N 2>&1 | tee "$D/servers.txt"; rm -rf "$O"/servers/env-* ;;
  leaks) rm -rf "$O/leaks"; KEEP=1 JOBS=$J "$W/cpython-env/bin/python" "$H/leaks.py" "$O/leaks" "$BIN" "$W/cpython-env/bin/python" $N 2>&1; cp "$O/leaks/table" "$D/leaks.txt"; rm -rf "$O"/leaks/env-* ;;
  results) (cd "$O" && ls -d pip/*.pip pip/*.txt pip/*.err tools/*.log sources/*.log suite-*.pip suite-*/*.txt many/*/got many/*/want many/*/pip 2> /dev/null) | tar -cJf "$D/logs.tar.xz" -C "$O" -T -; ls "$D"; du -sh "$D" | cut -f1; find "$D" -size +1M -printf 'above 1 MB: %f\n' ;;
  *) stop "unknown step $s" ;;
esac; done
say end
