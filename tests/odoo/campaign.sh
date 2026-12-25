#!/bin/bash
# campaign.sh [step...]: the whole comparison, one thing after another, for the virtual environments `cpy` and `lp` (setup.sh); a step may be run again.
# Steps: apps db web browser tests evented; the summary of each goes to $WORK/report/STEP.txt. Nothing else may run on the machine: the browser's tests have delays.
# LP=NAME: another virtual environment than `lp`, for another version of the interpreter (summaries STEP-NAME.txt); ONLY="group group": these groups of tests.
. "$(dirname "$0")/env.sh"; R=$WORK/report; mkdir -p "$R"; cd "$WORK" || exit 1; P=$WORK/cpy/bin/python; L=${LP:-lp}; S=; [ "$L" = lp ] || S=-$L
note() { echo "$(date -u +%H:%M:%S) $(cut -d' ' -f1-3 /proc/loadavg) $*" | tee -a "$R/log"; }
for s in ${*:-apps db web browser tests evented}; do note "$s $L"; case $s in
  apps) for v in cpy $L; do psql postgres -Atqc "select 1 from pg_database where datname = 'apps_$v'" | grep -q 1 || { "$HERE/apps.sh" $v; } 2>&1 | sed "s/^/$v /" | tee -a "$R/apps.txt"; done ;;
  db) $P "$HERE/dbcmp.py" apps_cpy "apps_$L" > "$R/db$S.txt"; sed -n 3p "$R/db$S.txt" ;;
  # both interpreters on the same two databases: what one made, the other must be able to serve
  web) for f in cpy $L; do for v in cpy $L; do FROM=$f "$HERE/web.sh" $f-$v $v > "$R/web-$f-$v.txt" 2>&1; sed -n 2p "$R/web-$f-$v.txt"; done; $P "$HERE/webcmp.py" web-$f-cpy web-$f-$L > "$R/webcmp-$f$S.txt"; head -n 1 "$R/webcmp-$f$S.txt"; done ;;
  browser) for v in cpy $L; do FROM=$L "$HERE/browser.sh" $v $v > "$R/browser-$v.txt" 2>&1; tail -n 1 "$R/browser-$v.txt"; done; $P "$HERE/brcmp.py" browser-cpy browser-$L > "$R/brcmp$S.txt"; tail -n 1 "$R/brcmp$S.txt" ;;
  # group by group, one interpreter after the other: the delays of both meet the same machine
  tests) while read -r g; do g=${g%%:*}; [ -z "$ONLY" ] || [[ " $ONLY " = *" $g "* ]] || continue; for v in cpy $L; do LIMIT=${LIMIT:-14400} $P "$HERE/tests.py" run $v $v $g < /dev/null; done; done < "$HERE/groups.txt" | tee -a "$R/tests-run.txt"; $P "$HERE/tests.py" compare cpy $L > "$R/tests$S.txt"; tail -n 1 "$R/tests$S.txt" ;;
  evented) for v in cpy $L; do FROM=cpy "$HERE/evented.sh" $v $v > "$R/evented-$v.txt" 2>&1; cat "$R/evented-$v.txt"; done ;;
  *) echo "unknown step $s"; exit 2 ;; esac; done; note end
