#!/bin/bash
# version.sh COMMIT HASH BEFORE [STEP ...]: a new version measured from end to end, one heavy thing at a time. HASH: the first characters of the sha256 of the program after
# `strip -s`, or `any`; BEFORE: OUT of the version to compare with. Steps, in this order: build suite again tests memory port alone speed results. A step that is done
# is not done again (delete its line in $OUT/done.txt to have it again). Everything is in .lake/final/measure-COMMIT; the summaries are copied to results/COMMIT after each
# step, to be committed by hand. A line `STEP name good` or `STEP name LOOK` for each; about 5 hours.
H=$(dirname "$(readlink -f "$0")"); R=$(realpath "$H/../.."); [ $# -ge 3 ] || { sed -n 2,6p "$0"; exit 1; }
V=$1 HASH=$2 BEFORE=$(realpath "$3"); shift 3; STEPS=${*:-build suite again tests memory port alone speed results}
export FINAL_WORK=$(realpath -m "${FINAL_WORK:-$R/.lake/final}"); export WT=$(realpath -m "$R/../v-$V") OUT=$FINAL_WORK/measure-$V RESULTS=$R/.lake/live-$V D=$H/results/$V C=$FINAL_WORK/python/python
mkdir -p "$OUT" "$D"; touch "$OUT/done.txt"; for d in "${LEAN_HOME:-$HOME/lean}"/lean-*/bin; do [ -d "$d" ] && export PATH=$PATH:$d; done
said() { echo "STEP $1 $2  $(date -u +%H:%M:%S)"; }
keep() { [ ! -d "$RESULTS" ] || cp -r "$RESULTS/." "$D/"; }
build() { [ -d "$WT" ] || git -C "$R" worktree add -q --detach "$WT" "$V" || return 1
  git -C "$WT" submodule update -q --init references/leanSpec; (cd "$WT" && lake build) > "$OUT/build.log" 2>&1 || return 1
  local s; s=$(mktemp); cp "$WT/.lake/build/bin/leanPython" "$s"; strip -s "$s"; s=$(sha256sum < "$s" | cut -c1-64); echo "after strip -s: $s"; [ "$HASH" = any ] || [ "${s#"$HASH"}" != "$s" ]; }
suite() { "$H/measure.sh" limits embed suite && [ -s "$OUT/our.jsonl" ] || { echo "the suite did not run"; exit 1; }; { cat "$RESULTS/about.txt"; echo; echo "Compared with $(basename "$BEFORE") (tests/final/two.py):"; python3 "$H/two.py" "$BEFORE" "$OUT"; } | tee "$D/suite.txt"
  python3 - "$OUT/our.jsonl" "$BEFORE/our.jsonl" <<'P'
import collections, json, sys
a, b = ({(r := json.loads(l))["name"]: r for l in open(f)} for f in sys.argv[1:])
# without the parameters of a subtest, where addresses may stand
bad = lambda r: collections.Counter((t[0], t[1].split(" ")[0]) for t in r["bad"])
worse = [k for k, r in a.items() if r["counts"] is None or r.get("broken") or k in b and bad(r) - bad(b[k])] + [k for k in b if k not in a]
print("worse, or without a result:", worse); sys.exit(bool(worse))
P
}
again() { "$H/again.sh" 2> /dev/null | tee "$D/again.txt"; [ "$(grep -cE '^ +[0-9]+ 0 ' "$D/again.txt")" -ge 20 ] && ! grep -qE '^ +[0-9]+ [1-9]' "$D/again.txt"; }
tests() { "$H/measure.sh" slow pyc user locales sort table rest big; keep; ! grep -v '^leanspec-suite' "$RESULTS/rest.txt" | grep -qv 'status 0' && grep -q '29 failed, 2792 passed' "$RESULTS/rest-leanspec-suite.txt"; }
memory() { "$H/memory.sh" 2560 1280 | grep -v '^\[' | tee "$D/memory.txt"; [ "$(grep -c '^0 parts$' "$D/memory.txt")" = 2 ] && [ "$(grep -c '^0 tests of 0 parts' "$D/memory.txt")" = 2 ]; }
port() { local d r=0 p; d=$(mktemp -d); gcc -O1 -shared -fPIC -w -I"$FINAL_WORK/cpython/Include" -I"$FINAL_WORK/python" "$H/port/varargs.c" -o "$d/varargs.so" || return 1; : > "$D/port.txt"
  for p in constants maths fold variadic; do for x in "cpy $C" "our $OUT/leanPython"; do set -- $x; PYTHONPATH=$d "$2" "$H/port/$p.py" > "$d/$1" 2>&1; done
    # an empty output, or the module that is not found, is no result
    [ "$(wc -l < "$d/cpy")" -gt 50 ] && ! grep -q 'Traceback\|partially init' "$d/cpy" || { echo "$p: CPython did not run it"; r=1; }
    { echo "$p: $(diff "$d/cpy" "$d/our" | grep '^[<>]' | grep -vc '__\(file\|cached\|loader\|spec\|doc\|name\|package\)__')"; diff "$d/cpy" "$d/our" | grep '^[<>]' | grep -v '__\(file\|cached\|loader\|spec\|doc\|name\|package\)__' | cut -c1-200; } >> "$D/port.txt"; done
  grep '^[a-z]*: ' "$D/port.txt"; [ $r = 0 ] && ! grep -E '^(maths|fold|variadic): ' "$D/port.txt" | grep -qv ': 0$'; }
# what needs a quiet machine or fails seldom, one by one
alone() { local t; [ -f "$WT/.lake/build/ir/LeanPythonTest/Crypto.setup.json" ] || (cd "$WT" && lake test) > "$OUT/lake-test.log" 2>&1; : > "$D/alone.txt"
  for n in Crypto Hosted; do t=$([ $n = Crypto ] && echo 100 || echo 20); echo "$n of $t: $(seq $t | N=$n xargs -P4 -I{} bash -c 'cd "$(mktemp -d)"; LEAN_PATH=$WT/.lake/build/lib/lean timeout 60 lean "$WT/LeanPythonTest/$N.lean" --setup "$WT/.lake/build/ir/LeanPythonTest/$N.setup.json" --json > /dev/null 2>&1; echo "status $?"' | sort | uniq -c | xargs)"; done | tee -a "$D/alone.txt"
  ! grep -v 'Crypto of 100: 100 status 0$\|Hosted of 20: 20 status 0$' "$D/alone.txt" | grep -q .; }
speed() { "$H/measure.sh" speed && [ -s "$RESULTS/speed/speed.md" ]; local r=$?; keep; return $r; }
results() { "$H/measure.sh" results; keep; find "$D" -size +1M; }
for s in $STEPS; do grep -qx "$s" "$OUT/done.txt" && { said "$s" "done before"; continue; }
  if "$s"; then said "$s" good; else said "$s" LOOK; [ "$s" != build ] || exit 1; fi
  echo "$s" >> "$OUT/done.txt"; done
echo VERSION DONE
