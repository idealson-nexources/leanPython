#!/bin/bash
# What a user does: a new virtual environment, `pip install` from PyPI without options or cache, then the program of each
# package (tests/packages/NAME.py) compared with what it prints under CPython (NAME.out), and `pip check`.
#   [EXE=interpreter] [D=work directory] tests/packages/pip.sh [package ...]
# One line per package: ok or FAILED, its version, and whether pip took a wheel of PyPI or compiled. Logs in $D.
HERE=$(cd "$(dirname "$0")" && pwd)
EXE=$(realpath "${EXE:-$HERE/../../.lake/build/bin/leanPython}") || exit 2
D=$(realpath "${D:-$(mktemp -d)}"); mkdir -p "$D"; echo "logs: $D"
unset PYTHONPATH PYTHONHOME LEANPYTHON_LIB
export PIP_NO_CACHE_DIR=1 PIP_DISABLE_PIP_VERSION_CHECK=1 PIP_NO_INPUT=1
rm -rf "$D/venv"; "$EXE" -m venv "$D/venv" || { echo "FAILED venv"; exit 1; }
export VIRTUAL_ENV=$D/venv PATH=$D/venv/bin:$PATH; cd "$D" || exit 1
[ $# = 0 ] && set -- markupsafe cffi greenlet psycopg2 lxml pillow python-ldap cryptography gevent numpy
bad=0
for n; do
  r=$n
  [ "$n" = psycopg2 ] && r=psycopg2-binary   # psycopg2 itself has no wheel for Linux
  [ "$n" = cffi ] && r="cffi setuptools"     # its program compiles a module
  expected=$HERE/$n.out
  [ "$(uname)" = Darwin ] && [ -f "$HERE/$n.darwin.out" ] && expected=$HERE/$n.darwin.out   # CPython prints something else there
  s=$SECONDS
  # shellcheck disable=SC2086
  if ! timeout 1500 pip install $r > "$n.pip" 2>&1; then
    echo "FAILED $n: pip install: $(grep -v '^ *$' "$n.pip" | tail -1 | cut -c1-200)"; bad=1; continue
  fi
  how="wheel"; grep -q "Building wheel for" "$n.pip" && how="compiled"
  v=$(grep -h '^Successfully installed' "$n.pip" | cut -d' ' -f3-)
  t=$SECONDS
  timeout 300 python -W ignore -P "$HERE/$n.py" > "$n.txt" 2> "$n.err"; c=$?; cp "$expected" "$n.out"
  # what must also last: many times the same (`_long`); in what order objects end (`_order`)
  for more in long order; do
    if [ $c = 0 ] && [ -e "$HERE/${n}_$more.py" ]; then
      timeout 900 python -W ignore -P "$HERE/${n}_$more.py" >> "$n.txt" 2> "$n.err"; c=$?; cat "$HERE/${n}_$more.out" >> "$n.out"
    fi
  done
  if [ $c = 0 ] && cmp -s "$n.txt" "$n.out"; then
    echo "ok     $n ($how, pip $((t - s)) s, program $((SECONDS - t)) s) ${v:-already installed}"
  else
    echo "FAILED $n ($how, exit code $c) $v: $(diff "$n.txt" "$n.out" | sed -n 2p | cut -c1-150) $(tail -n 1 "$n.err" | cut -c1-150)"; bad=1
  fi
done
pip check || bad=1
exit $bad
