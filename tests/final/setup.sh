#!/bin/bash
# setup.sh [STEP ...]: what measure.sh needs, in a new Ubuntu 24.04 container, as root, from a clone of this repository. Steps, by default all, in this order:
#   packages   Ubuntu's: what CPython is built with, what its tests start, the sources of the locales
#   cpython    FINAL_WORK/cpython: the sources of CPython 3.12.16, never built; FINAL_WORK/ct: the folder of its tests, as final.py wants it
#   python     FINAL_WORK/python: a copy of these sources, built without any option (about 10 minutes); PYTHON in README.md
#   reference  what CPython gave, from reference/: nothing of it has to be run again
#   user       FINAL_USER (default /tmp/nr): what user/user.sh wants, for an ordinary user: that CPython, 28 locales
# The interpreter itself is made by tests/build.sh. A step that is done is not done again: remove what it made to do so.
# Network: Ubuntu's archive and github.com. FINAL_WORK: default .lake/final of the repository.
set -eo pipefail
H=$(dirname "$(readlink -f "$0")"); W=$(realpath -m "${FINAL_WORK:-$H/../../.lake/final}"); N=${FINAL_USER:-/tmp/nr}; TAG=v3.12.16
mkdir -p "$W"
for s in ${*:-packages cpython python reference user}; do echo "== $(date -u +%H:%M:%S) $s"; case $s in
  packages)
    export DEBIAN_FRONTEND=noninteractive; apt-get update -q | tail -n 1
    # --no-upgrade: what the image has stays as it is. No tk-dev: the CPython of the reference has no _tkinter. gdb, openssl: programs that tests start; valgrind: the measure of speed; tcl, tk: what our _tkinter opens
    apt-get install -y -q --no-upgrade gcc g++ make pkg-config git curl xz-utils zstd perl file gdb valgrind openssl procps locales tzdata \
      libssl-dev libffi-dev libsqlite3-dev libbz2-dev liblzma-dev libreadline-dev libncurses-dev libgdbm-dev libgdbm-compat-dev libdb-dev uuid-dev zlib1g-dev \
      tcl8.6 tk8.6 libtk8.6 | tail -n 1 ;;
  cpython)
    [ -d "$W/cpython" ] || { rm -rf "$W/cpython.n"; git clone -q -c advice.detachedHead=false --depth 1 -b $TAG https://github.com/python/cpython "$W/cpython.n"; mv "$W/cpython.n" "$W/cpython"; }
    [ "$(git -C "$W/cpython" rev-parse HEAD)" = 2c2462afc5d978d31f3d073001fc202d269917ff ] || { echo "$TAG is not the commit of the reference"; exit 1; }
    # only the tests: the rest of Lib would hide the library inside the binary
    mkdir -p "$W/ct"; ln -sfn "$W/cpython/Lib/test" "$W/ct/test" ;;
  python)
    [ -f "$W/python/built" ] || { rm -rf "$W/python"; cp -r "$W/cpython" "$W/python"; cd "$W/python"
      { ./configure && make -j"$(getconf _NPROCESSORS_ONLN)"; } > "$W/python.log" 2>&1 || { tail -n 20 "$W/python.log"; exit 1; }
      touch built; cd "$H"; }
    "$W/python/python" -VV
    "$W/python/python" -c 'import _bz2, _ctypes, _curses, _dbm, _gdbm, _hashlib, _lzma, _sqlite3, _ssl, _uuid, readline, zlib' ;;
  reference)
    mkdir -p "$W/rehearsal"
    xz -dc "$H/reference/cpython-3.12.16.jsonl.xz" > "$W/cpy.jsonl"
    # the pass before this one: what sort.py calls the rehearsal
    cp "$W/cpy.jsonl" "$W/rehearsal/"; xz -dc "$H/reference/acc1534.jsonl.xz" > "$W/rehearsal/our.jsonl"; wc -l "$W/cpy.jsonl" "$W/rehearsal/our.jsonl" | head -n 2 ;;
  user)
    case $N in /root/*) echo "FINAL_USER: a folder that an ordinary user can reach"; exit 1 ;; esac
    mkdir -p "$N"/{c,loc,ours/mods,ours/suite,home,work,out}
    # real files, not links: this user cannot read below /root
    [ -f "$N/c/python" ] || { cd "$W/python"; cp -rL --parents Include Lib Makefile Modules/Setup.local pybuilddir.txt pyconfig.h "$(cat pybuilddir.txt)" "$N/c/"; find "$N/c" -name __pycache__ -prune -exec rm -rf {} +; cp python "$N/c/python"; cd "$H"; }
    ln -sfn "$N/c/Lib/test" "$N/ours/suite/test"
    while read -r name source charmap; do [ -d "$N/loc/$name" ] || localedef --no-archive -c -i "$source" -f "$charmap" "$N/loc/$name" 2> /dev/null || [ -d "$N/loc/$name" ] || echo "no locale $name"; done < "$H/user/locales"
    tar -xJf "$H/reference/user-cpython-3.12.16.tar.xz" --no-same-owner -C "$N/out"
    chmod -R a+rX "$N"; chown nobody:nogroup "$N"/{home,work,out}
    echo "$(ls "$N/loc" | wc -l) locales, $(ls "$N"/out/cpy-* | wc -l) results of CPython"
    setpriv --reuid=65534 --regid=65534 --clear-groups env -i LOCPATH="$N/loc" "$N/c/python" -c 'import locale, ssl, sqlite3; print(locale.setlocale(locale.LC_ALL, "fr_FR.UTF-8"), "for uid 65534")' ;;
  *) echo "unknown step $s"; exit 1 ;;
esac; done
