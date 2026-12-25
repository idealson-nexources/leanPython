#!/bin/bash
# memory.sh MB ...: the parts of the suite while each process may have only so many megabytes of addresses (RLIMIT_AS), with ours and with CPython.
# Then what CPython does not do in the same place: a process ended by a signal, `INTERNAL PANIC`, a part without a result; and what fails only then.
# The steps `embed` and `suite` of measure.sh come first; WT, OUT, PYTHON, FINAL_WORK, JOBS and ONLY as for it. About 25 minutes a limit.
H=$(dirname "$(readlink -f "$0")"); export FINAL_WORK=$(realpath -m "${FINAL_WORK:-$H/../../.lake/final}") WT=$(realpath "${WT:-$H/../..}") JOBS=${JOBS:-3}
O=$(realpath -m "${OUT:-$FINAL_WORK/measure}"); C=${PYTHON:-$FINAL_WORK/python/python}; B=$O/leanPython; export EMBED=$O/embed MODS=$O/our/mods-$(sha256sum "$B" | cut -c1-16)
[ -d "$MODS" ] || { echo "run the step suite of measure.sh first" >&2; exit 1; }
for mb; do export OUT=$O-mem$mb; mkdir -p "$OUT"
  for x in "our $B" "cpy $C"; do set -- $x; (ulimit -v $((mb * 1024)); python3 "$H/final.py" run "$1" "$2") > "$OUT/$1.log" 2>&1; tail -n 1 "$OUT/$1.log"; done
  echo "== $mb MB"; python3 "$H/memory.py" "$O" "$OUT" "$FINAL_WORK/cpy.jsonl"
done
