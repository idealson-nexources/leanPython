#!/bin/bash
# campaign.sh [step...]: the whole comparison, one thing after another, for the virtual environments `cpy` and `lp` (setup.sh); a step may be run again.
# Steps: apps db web browser tests; the summary of each goes to $WORK/report/STEP.txt. Nothing else may run on the machine: the browser's tests have delays.
. "$(dirname "$0")/env.sh"; R=$WORK/report; mkdir -p "$R"; cd "$WORK" || exit 1; P=$WORK/cpy/bin/python
note() { echo "$(date -u +%H:%M:%S) $(cut -d' ' -f1-3 /proc/loadavg) $*" | tee -a "$R/log"; }
for s in ${*:-apps db web browser tests}; do note "$s"; case $s in
  apps) for v in cpy lp; do psql postgres -Atqc "select 1 from pg_database where datname = 'apps_$v'" | grep -q 1 || { "$HERE/apps.sh" $v; } 2>&1 | sed "s/^/$v /" | tee -a "$R/apps.txt"; done ;;
  db) $P "$HERE/dbcmp.py" apps_cpy apps_lp > "$R/db.txt"; tail -n 1 "$R/db.txt" ;;
  # both interpreters on the same two databases: what one made, the other must be able to serve
  web) for f in cpy lp; do for v in cpy lp; do FROM=$f "$HERE/web.sh" $f-$v $v > "$R/web-$f-$v.txt" 2>&1; sed -n 2p "$R/web-$f-$v.txt"; done; $P "$HERE/webcmp.py" web-$f-cpy web-$f-lp > "$R/webcmp-$f.txt"; tail -n 1 "$R/webcmp-$f.txt"; done ;;
  browser) for v in cpy lp; do FROM=lp "$HERE/browser.sh" $v $v > "$R/browser-$v.txt" 2>&1; tail -n 1 "$R/browser-$v.txt"; done; $P "$HERE/brcmp.py" browser-cpy browser-lp > "$R/brcmp.txt"; tail -n 1 "$R/brcmp.txt" ;;
  # group by group, one interpreter after the other: the delays of both meet the same machine
  tests) while read -r g; do g=${g%%:*}; for v in cpy lp; do LIMIT=${LIMIT:-14400} $P "$HERE/tests.py" run $v $v $g < /dev/null; done; done < "$HERE/groups.txt" | tee -a "$R/tests-run.txt"; $P "$HERE/tests.py" compare cpy lp > "$R/tests.txt"; tail -n 1 "$R/tests.txt" ;;
  *) echo "unknown step $s"; exit 2 ;; esac; done; note end
