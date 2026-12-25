#!/bin/bash
# run.sh INTERPRETER OUT SCRIPT [ARGUMENT...]: one program in a clean environment; its output, its errors and how it ended go to OUT.{out,err,end}.
# SITE: directory of the packages, DSN: the database, HOME_DIR: an empty home, INPUT: its standard input, MARK: its last line, CORPUS and CASES: for the common corpus.
# No replacement of a package, no library from disk, no cache of compiled code: nothing but the program named here answers.
exe=$1; out=$2; shift 2; mkdir -p "$(dirname "$out")"
env -i PATH=/usr/bin:/bin HOME="${HOME_DIR:-$HOME}" ${SITE:+PYTHONPATH="$SITE"} ${DSN:+DSN="$DSN"} ${CORPUS:+C123_CORPUS="$CORPUS"} ${CASES:+C123_CASES="$CASES"} LANG=C.UTF-8 TZ=UTC PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 LEANPYTHON_CACHE= "$exe" -s -X faulthandler "$@" > "$out.out" 2> "$out.err" < "${INPUT:-/dev/null}"
code=$?; if [ $code -gt 128 ]; then how="signal $((code - 128))"; else how="exit $code"; fi
sum=$( (shasum -a 256 "$exe" 2> /dev/null || sha256sum "$exe") | cut -d' ' -f1); last=$(tail -1 "$out.out"); [ "$last" = "${MARK:-END}" ] && last=yes || last=no
echo "{\"end\": \"$how\", \"code\": $code, \"end_mark\": \"$last\", \"interpreter_sha256\": \"$sum\"}" | tee "$out.end"
