#!/bin/bash
# longleak.sh: the two alerts of leaks.py, alone, 40 parts of 30 seconds, main (e1ccb72) and CPython at the same time
cd /home/user/leanPython/.lake; N=$PWD/f-e1ccb72; R=$PWD/results/e1ccb72/long; mkdir -p $R $N/ll/src; L=$PWD/f-18f0acb/leaks; export LEAN_ABORT_ON_PANIC=1 KEEP=1 LEAK_CERT=$L/cert.pem; ulimit -c 0
cp $L/src/aiohttp_get.py $L/src/uvloop_sleep.py $N/ll/src/; $N/leanPython -m venv $N/ll/env-ours
$N/ll/env-ours/bin/python -m pip install -q $($L/env-cpython/bin/python -m pip list --format=freeze 2>/dev/null | grep -i "^aiohttp=\|^uvloop=") 2>&1 | grep -v notice
until grep -q "AFTER DONE" after.log; do sleep 3; done; echo "== $(date -u +%T) long"
for o in aiohttp_get uvloop_sleep; do for w in ours cpython; do P=$L/env-cpython; [ $w = cpython ] || P=$N/ll/env-ours; setsid -w timeout 2400 $P/bin/python -P -W ignore $N/ll/src/$o.py 30 40 > $R/$o-$w.txt 2>&1 & done; done; wait; tail -n 2 $R/*.txt | cut -c1-600; echo "== $(date -u +%T) LONG DONE"
