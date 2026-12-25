#!/bin/bash
# Compile the extension modules of this directory with CPython 3.12's headers and compare what their programs print with CPython.
# run.sh python3.12 [name ...]: the CPython that gives the headers and the expected output; LEANPYTHON: the interpreter (default: the built one).
cd "$(dirname "$0")" || exit 2
py=${1:?usage: run.sh python3.12 [name ...]}; shift
lean=${LEANPYTHON:-$PWD/../../.lake/build/bin/leanPython}
# what is written and what is reported come in one order; a buffered text would also be held by CPython's sys.stdout
export PYTHONUNBUFFERED=1
# a panic of Lean stops the program
export LEAN_ABORT_ON_PANIC=1
out=$(mktemp -d); trap 'rm -rf "$out"' EXIT
inc=$("$py" -c 'import sysconfig; print(sysconfig.get_path("include"))')
suffix=$("$py" -c 'import sysconfig; print(sysconfig.get_config_var("EXT_SUFFIX"))')
# `pegen` needs `_PyRuntime`, which is not there on macOS
# macOS: the names of the interpreter are found when the module is loaded
undefined=; [ "$(uname)" = Darwin ] && undefined="-undefined dynamic_lookup"
bad=0
for c in ${@:-$(ls *.c | sed 's/\.c$//')}; do
  c=${c%.c}
  ${CC:-gcc} -shared -fPIC $undefined -w -Werror=implicit-function-declaration -I"$inc" "$c.c" -o "$out/$c$suffix" || { bad=1; continue; }
  PYTHONPATH=$out "$py" "test_$c.py" > "$out/$c.want" 2>&1; echo "exit status $?" >> "$out/$c.want"
  PYTHONPATH=$out timeout 180 "$lean" "test_$c.py" > "$out/$c.got" 2>&1; echo "exit status $?" >> "$out/$c.got"
  if diff "$out/$c.want" "$out/$c.got"; then echo "ok $c"; else echo "FAILED $c"; bad=1; fi
done
exit $bad
