#!/bin/bash
# The replacements of third-party packages (PythonLib/src) against the real packages: each tests/replacements/NAME.py is run, and its output compared
# line by line with NAME.out, recorded with CPython 3.12 and the real package (its version is given at the top of NAME.py).
# A line may say "not implemented" where the package has a result: a replacement does not cover everything, but it must say so.
# Usage: tests/replacements.sh [-v] [NAME ...]   (-v shows the refusals too)   EXE= chooses the interpreter
cd "$(dirname "$0")/.." || exit 1
EXE=${EXE:-.lake/build/bin/leanPython} verbose=0 bad=0
[ "$1" = -v ] && verbose=1 && shift
[ $# = 0 ] && set -- $(cd tests/replacements && ls *.py | sed 's/\.py$//')
for n; do
  LEANPYTHON_REPLACEMENTS=1 PYTHONDONTWRITEBYTECODE=1 "$EXE" tests/replacements/$n.py 2>&1 |
    awk -v n=$n -v v=$verbose -v out=tests/replacements/$n.out '
      { r = (getline want < out) > 0; all++ }
      r && $0 == want { next }
      r && /not implemented/ { refused++; if (v) print "  refused: " substr(want, 1, 200); next }
      { wrong++; if (wrong <= 20) print "  package: " substr(want, 1, 200) "\n  ours:    " substr($0, 1, 200) }
      END { while ((getline want < out) > 0) { wrong++; missing++ }
            if (missing) print "  the output stops " missing " lines too early"
            printf "%s: %s, %d results as in the package, %d not implemented, %d wrong\n", wrong ? "FAIL" : "PASS", n, all - refused - wrong + missing, refused, wrong
            exit wrong > 0 }' || bad=1
done
exit $bad
