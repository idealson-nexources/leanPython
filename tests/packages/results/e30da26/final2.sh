#!/bin/bash
# final2.sh COMMIT [HASH after strip -s]: the last version, each thing once
M=/home/user/leanPython; cd $M/.lake; T=$(git -C $M rev-parse "$1") || exit 1; h=${T:0:7}; G=/home/user/last-$h; N=$PWD/f-$h; R=$PWD/results/$h; C=$PWD/final/cpython-env/bin/python; K=$M/tests/packages; say() { echo "== $(date -u +%H:%M:%S) $*"; }
say build $h; git clone -q --shared $M $G || exit 1; (cd $G; git remote set-url --push origin no-push; git fetch -q $M $T; git checkout -q --detach $T; [ "$(git rev-parse HEAD)" = $T ] || exit 1
mkdir -p .lake; cp -a /home/user/cand/.lake/build .lake/; ln -sfn $M/.lake/final .lake/final; bash tests/build.sh /root/lean > .lake/build.log 2>&1) || { echo "BUILD FAILED"; exit 1; }
mkdir -p $N $R; cp $G/.lake/build/bin/leanPython $N/leanPython; B=$N/leanPython; cp $B $N/st; strip -s $N/st; H=$(sha256sum < $N/st | cut -d' ' -f1); rm $N/st; echo "stripped $H"; [ -z "$2" ] || [ "$H" = "$2" ] || { echo "WRONG HASH"; exit 1; }
export LEAN_ABORT_ON_PANIC=1 S=$PWD/next/src; ulimit -c 0; good() { [ "$(sha256sum < "$(readlink -f "$1")")" = "$(sha256sum < $B)" ] || { echo "WRONG PROGRAM $1"; exit 1; }; }
env() { $B -m venv $N/$1; $N/$1/bin/python -m pip install -q "${@:2}" 2>&1 | grep -v -i "notice\|warn"; good $N/$1/bin/python; }
say capi, c-dict-tuple, pip; LEANPYTHON=$B bash $G/tests/capi/run.sh $C > $R/capi.txt 2>&1; echo "status $?" | tee -a $R/capi.txt; grep -c "^ok" $R/capi.txt; grep "^FAILED" $R/capi.txt
PYTHONPATH=oj/ct $B results/c-dict-tuple/test_ctup.py 2>&1 | tee $R/c-dict-tuple.txt; EXE=$B D=$N/pip $K/pip.sh 2>&1 | tee $R/pip.txt | cut -c1-200
say many; $C $K/many.py $N/many $B $C --jobs 3 --warnings default > $N/many.log 2>&1; cut -f2 $N/many/results | sort | uniq -c; grep -v "	ok	" $N/many/results | cut -c1-300; cp $N/many/results $R/many-warnings.txt
say environments; env su $(gel3/su/bin/python -m pip list --format=freeze 2>/dev/null | grep -v "^pip=="); sed -i 's/^has_IPv6 = has_IPv6()/has_IPv6 = False/' $N/su/lib/python3.12/site-packages/uvloop/_testbase.py; env rep $(fix/rep/bin/python -m pip list --format=freeze 2>/dev/null | grep -v "^pip=="); env ms msgspec==0.23.0 pytest attrs pyyaml tomli_w tomli msgpack
say greenlet and gevent, limit; (export N="greenlet gevent"; RESULTS=$R OUT=$M/.lake/f-$h/packages WT=$G BUILD=$G $K/final.sh suites) 2>&1 | cut -c1-300 > $N/gg.log & $K/suites/psycopg2.sh $C $K/limit.py $N/limit $B > $R/limit.txt 2>&1 & wait
cat $N/gg.log; diff <(sort $K/suites/gevent.txt) <(sort $R/suite-gevent.all) | grep '^[<>]'; grep "^FAIL:\|^ERROR:" $R/suite-greenlet.txt; cut -c1-4 $R/limit.txt | sort | uniq -c; grep "^BAD" $R/limit.txt | cut -c1-200
say uvloop, collect, msgspec; sed -n '/^suite-uvloop/s/| *[0-9][0-9]* *|/| 1 |/p' $K/repeat-suites.txt > $N/one.txt; $C $K/repeat.py $N/suites $N/su/bin/python $N/one.txt --jobs 1 suite-uvloop > $N/uv.log 2>&1 &
(for e in 0 1; do timeout 900 $N/su/bin/python -P $K/results/capi-leak/collect.py $PWD/f-18f0acb/ext 120 $e 2>&1 | tail -n 3; done > $R/collect.txt) &
(mkdir $N/box; cp -r ms-src/msgspec-0.23.0/tests $N/box/; [ ! -f ms-src/msgspec-0.23.0/conftest.py ] || cp ms-src/msgspec-0.23.0/conftest.py $N/box/; cd $N/box; setsid -w timeout 1200 $N/ms/bin/python -m pytest -q -p no:cacheprovider --tb=short -rfE tests/unit > $R/msgspec.txt 2>&1) & wait
cut -c1-700 $N/uv.log; cp $N/suites/table $R/uvloop.txt; cat $R/collect.txt; tail -n 1 $R/msgspec.txt; diff <(grep "^FAILED\|^ERROR" f-5c6d27e/ms-0.23.0-ours.txt | cut -d' ' -f1,2 | sort) <(grep "^FAILED\|^ERROR" $R/msgspec.txt | cut -d' ' -f1,2 | sort)
say threads; $C $K/repeat.py $N/repeat $N/rep/bin/python $K/repeat.txt --jobs 3 > $N/repeat.log 2>&1; cp $N/repeat/table $R/repeat.txt; diff <(cut -d'|' -f1-3 results/18f0acb/repeat.txt) <(cut -d'|' -f1-3 $R/repeat.txt) | cut -c1-300 && echo "threads: the same as 18f0acb"
say FINAL DONE
