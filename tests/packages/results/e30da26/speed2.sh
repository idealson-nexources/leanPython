#!/bin/bash
# speed2.sh: after final2.sh, alone: tests/speed of e30da26, CPython 3.12.13 (PGO, LTO, BOLT) as for 5c54401; `spec` needs leanSpec and is left out
cd /home/user/leanPython/.lake; until grep -q "FINAL DONE" final2.log; do sleep 5; done; h=e30da26; N=$PWD/f-$h; R=$PWD/results/$h/speed; mkdir -p $R; C=$(readlink -f final/cpython-env/bin/python); export SPEED_DIR=$N/speed CPYTHON=$C COMMIT=$h; mkdir -p $SPEED_DIR; unset LEAN_ABORT_ON_PANIC
echo "== $(date -u +%T) speed"; for n in numpy greenlet; do final/cpython-env/bin/python -m pip install -q --target $SPEED_DIR/sites/$n $n 2>&1 | grep -v notice; done
python3 /home/user/last-$h/tests/speed/speed.py $N/leanPython instr time64 start gen venv pass alloc misc report 2>&1 | tail -n 14; cp $SPEED_DIR/out/* $R/; cat $R/mean.json; echo; echo "== $(date -u +%T) SPEED DONE"
