#!/bin/bash
# measure.sh [STEP ...]: the final measure of the commit that the worktree WT is at. setup.sh and tests/build.sh come first; README.md says what each step is for.
# Steps, by default all, in this order:   limits embed suite slow pyc user locales sort table rest big speed results
# Each may be run again by itself, and `suite` goes on where it stopped. What counts is copied to RESULTS.
#   WT       the worktree that is measured, built by its tests/build.sh and touched by nobody (default: this clone)
#   FINAL_WORK, FINAL_USER   as for setup.sh      BUILD    where the binary is, if not in WT
#   OUT      default FINAL_WORK/measure           RESULTS  default tests/final/results of this clone
#   PYTHON   CPython 3.12.16 (default: that of setup.sh)           PYTHON13  a CPython 3.12 that is installed, built with PGO: for `rest` and `speed`
#   N        only these checks of `rest` ("capi leanspec"), tests of `big` ("test_set"), steps of `speed` ("instr start")
#   ONLY     only the parts that this regular expression finds, for `suite` and `pyc`
#   JOBS     parts at a time (3)                  EMBED    the installation that `embed` makes, or one made before
H=$(dirname "$(readlink -f "$0")"); R=$(realpath "${WT:-$H/../..}"); export FINAL_WORK=$(realpath -m "${FINAL_WORK:-$H/../../.lake/final}") FINAL_USER=${FINAL_USER:-/tmp/nr}
B=$(realpath "${BUILD:-$R}"); export WT=$R OUT=$(realpath -m "${OUT:-$FINAL_WORK/measure}") JOBS=${JOBS:-3}; BIN=$OUT/leanPython; P=${EMBED:-$OUT/embed}; unset EMBED
C=${PYTHON:-$FINAL_WORK/python/python}; D=$(realpath -m "${RESULTS:-$H/results}"); mkdir -p "$OUT" "$D"
export LEANPYTHON_CACHE=$OUT/cache; unset LEANPYTHON_LIB LEANPYTHON_REPLACEMENTS PYTHONPATH PYTHONDONTWRITEBYTECODE
say() { echo "== $(date -u +%H:%M:%S) $* (load $(cut -d' ' -f1 /proc/loadavg))" | tee -a "$D/steps.txt"; }
stop() { echo "STOPPED: $*" | tee -a "$D/steps.txt" >&2; exit 1; }
[ -z "$(git -C "$R" status --porcelain -- ':!tests/final/results' ':!tests/packages/results' ':!tests/odoo/results')" ] || stop "$R is not clean: a result belongs to a commit"
[ -x "$C" ] || stop "no CPython at $C: setup.sh"
# the binary of the whole measure: a copy, so that nothing can replace it on the way
if [ ! -f "$BIN" ]; then cp -p "$B/.lake/build/bin/leanPython" "$BIN" || stop "no binary in $B: tests/build.sh"; fi
cmp "$BIN" "$B/.lake/build/bin/leanPython" || stop "$B holds another binary than the one measured in $OUT"
for d in "${LEAN_HOME:-$HOME/lean}"/lean-*/bin; do [ -d "$d" ] && export PATH=$PATH:$d; done
K=$(sha256sum "$BIN" | cut -c1-16); mods() { ls -d "$OUT/our/mods-$K" 2> /dev/null || stop "run the step suite first"; }
{ git -C "$R" log -1 --format='%H %cd %s' --date=iso; sha256sum "$BIN" | cut -d' ' -f1; "$C" -VV; . /etc/os-release; echo "$PRETTY_NAME, $(uname -r), $(getconf _NPROCESSORS_ONLN) processors, $(free -h | awk '/^Mem/{print $2}'), $(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2 | xargs)"; } > "$D/about.txt"
# one check of `rest`: its log is kept, one line says how it ended
check() { local n=$1 s=$SECONDS; shift; [[ -z $N || " $N " = *" $n "* ]] || return 0; (cd "$R" && timeout -k 9 "${T:-7200}" "$@") > "$D/rest-$n.txt" 2>&1 < /dev/null; echo "$n status $? $((SECONDS - s)) s: $(grep -v '^ *$' "$D/rest-$n.txt" | tail -n 1 | cut -c1-200)" | tee -a "$D/rest.txt"; }
python13() { [ -n "$PYTHON13" ] || { command -v uv > /dev/null || python3 -m pip install -q --break-system-packages uv; uv python install -q 3.12.13; PYTHON13=$(uv python find --no-project 3.12.13); }; [ -x "$PYTHON13" ] || stop "no CPython 3.12.13"; }
for s in ${*:-limits embed suite slow pyc user locales sort table rest big speed results}; do say "$s"; case $s in
  limits) python3 "$H/limits.py" "$R/README.md" | tee "$D/limits.txt" ;;
  # the tool of this clone, as all scripts, from a folder of $B that git ignores: it builds the tree that is one level above it
  embed) [ -e "$P" ] || [ "$B/.lake/build/lib/embed/libpython3.12.so.1.0" -nt "$B/.lake/build/bin/leanPython" ] || (cp "$H/../../tools/libpython.py" "$B/.lake/" && cd "$B" && python3 .lake/libpython.py) > "$OUT/libpython.log" 2>&1 || stop "libpython: $(tail -n 2 "$OUT/libpython.log")"
    [ -e "$P" ] || "$H/embed.sh" "$B" "$P" > "$OUT/embed.log" 2>&1 || { rm -rf "$P"; stop "embed: $(tail -n 2 "$OUT/embed.log")"; }
    cmp "$BIN" "$P/bin/python3.12" || stop "$P holds another binary" ;;
  suite) [ -f "$OUT/cpy.jsonl" ] || cp "$FINAL_WORK/cpy.jsonl" "$OUT/" || stop "setup.sh reference"
    [ -f "$P/bin/Programs/_testembed" ] || stop "run the step embed first"
    EMBED=$P python3 "$H/final.py" run our "$BIN" > "$OUT/suite.log" 2>&1; tail -n 2 "$OUT/suite.log" ;;
  slow) python3 "$H/final.py" slow "$C" | tee "$D/slow.txt" ;;
  pyc) mkdir -p "$OUT-pyc"; OUT=$OUT-pyc PYC=1 JOBS=2 ONLY=${ONLY:-'^test_ctypes|^test_tracemalloc$|^test_sys_settrace$'} python3 "$H/final.py" run our "$BIN" | tail -n 1
    python3 "$H/two.py" "$OUT" "$OUT-pyc" | tee "$D/pyc.txt" | tail -n 20 ;;
  user) m=$(mods) || exit 1; JOBS=2 "$H/user/user.sh" our "$BIN" "$m" > "$D/user.log" 2>&1; "$H/user/user.sh" diff | tee "$D/user.txt" ;;
  locales) (cd "$R" && python3 tests/locales.py "$BIN" "$C") | tee "$D/locales.txt" | tail -n 3 ;;
  sort) python3 -B "$H/sort.py" > "$D/sort.md"; grep '^##' "$D/sort.md" ;;
  table) python3 "$H/final.py" table > "$D/table.md"; sed -n '/parts of/,/^As CPython/p' "$D/table.md" ;;
  rest) python13; [ -n "$N" ] || : > "$D/rest.txt"; export LEANPYTHON=$BIN PATH=$(dirname "$PYTHON13"):$PATH; c=$P/bin/python3.12-config
    check conformance ./test_conformance.sh
    LEANPYTHON_GCCHECK=1 check conformance-gccheck ./test_conformance.sh
    check capi tests/capi/run.sh "$PYTHON13"
    check embed tests/embed.sh "$c"; check embed-static tests/embed.sh "$c" static
    EXE=$BIN check replacements tests/replacements.sh
    git -C "$R" submodule update -q --init --depth 1 references/leanSpec
    # the first script asks CPython too, with the real pydantic
    e=$FINAL_WORK/leanspec-env; [ -x "$e/bin/python3" ] || { "$PYTHON13" -m venv "$e" && "$e/bin/python3" -m pip install -q pydantic; }
    check leanspec env "PATH=$e/bin:$PATH" ./test_leanspec.sh; check leanspec-imports ./test_leanspec_imports.sh
    # leanSpec's own suite: 29 failures are expected, as with CPython without lean_multisig_py
    T=14400 LEAN_ENV=test LEANPYTHON_REPLACEMENTS=1 check leanspec-suite env -C references/leanSpec "$BIN" -c "import sys, pytest; sys.path[1:1] = ['src', 'packages/testing/src']; sys.exit(pytest.main(['-q', 'tests/lean_spec']))"
    [ -x "$R/.lake/build/bin/leanPython" ] && check lake-test lake test || echo "lake-test: not run, the build is elsewhere" | tee -a "$D/rest.txt" ;;
  big) m=$(mods) || exit 1; : > "$D/big.txt"  # two tests that need a machine that does nothing else
    for t in "test_hashlib HashLibTestCase.test_sha256_update_over_4gb" "test_set TestFrozenSet.test_hash_effectiveness"; do set -- $t; [[ -z $N || " $N " = *" $1 "* ]] || continue; for x in ours cpython; do
      w=$(mktemp -d); a=$SECONDS
      if [ $x = ours ]; then e=(env "LEANPYTHON_LIB=$R/PythonLib/src:$R/PythonLib/cpython:$m:$FINAL_WORK/ct" "LD_PRELOAD=$m/missing.so" "$BIN"); else e=("$C"); fi
      (cd "$w" && timeout 3000 "${e[@]}" -m unittest "test.$1.$2") > "$OUT/big-$x-$1.txt" 2>&1; r=$?; rm -rf "$w"
      echo "$1 $x status $r $((SECONDS - a)) s: $(tail -n 1 "$OUT/big-$x-$1.txt")" | tee -a "$D/big.txt"; done; done ;;
  speed) python13; export SPEED_DIR=${SPEED_DIR:-$FINAL_WORK/speed}; git -C "$R" submodule update -q --init --depth 1 references/leanSpec
    for n in numpy greenlet; do [ -d "$SPEED_DIR/sites/$n/$n" ] || "$PYTHON13" -m pip install -q --target "$SPEED_DIR/sites/$n" $n; done
    # as tests/speed/README.md says; the program itself has no pip: that of a venv
    [[ -z $N || " $N " = *" spec "* ]] && for x in "cpython $PYTHON13" "ours $BIN"; do set -- $x; p=$SPEED_DIR/pip-$1; [ -d "$SPEED_DIR/leanspec/$1/numba" ] || { { [ -x "$p/bin/python" ] || "$2" -m venv "$p"; } && "$p/bin/python" -m pip install -q --target "$SPEED_DIR/leanspec/$1" pydantic httpx aiohttp cryptography numpy numba aioquic \
      pyyaml prometheus-client pycryptodome pytest pytest-asyncio hypothesis; } || echo "leanSpec's packages for $1 are not installed: the step spec is left out"; done
    CPYTHON=$PYTHON13 python3 "$R/tests/speed/speed.py" "$BIN" $N ${N:+report} 2>&1 | tee "$OUT/speed.log" | tail -n 5; mkdir -p "$D/speed"; cp "$SPEED_DIR"/out/* "$D/speed/" ;;
  results) xz -9e -c "$OUT/our.jsonl" > "$D/our.jsonl.xz"; cp "$OUT/our.about.jsonl" "$D/"; [ ! -f "$OUT/slow.jsonl" ] || cp "$OUT/slow.jsonl" "$D/"; xz -9e -c "$OUT/suite.log" > "$D/suite.log.xz"
    # the logs of what is not as with CPython, for whoever has to explain it from elsewhere
    (cd "$OUT/our" && python3 - "$OUT" <<'P' | tar -cJf "$D/logs.tar.xz" -T -
import json, os, sys
for l in open(sys.argv[1] + "/our.jsonl"):
    r = json.loads(l)
    if r["bad"] or r["counts"] is None or r.get("broken"):
        for f in sorted(os.listdir(".")):
            if f.startswith(r["name"] + ".") and f.endswith(".txt") and os.path.getsize(f) < 4e6: print(f)
P
    ); du -sh "$D" | cut -f1; ls "$D"; find "$D" -size +1M -printf 'above 1 MB: %f\n' ;;
  *) stop "unknown step $s" ;;
esac; done
say end
