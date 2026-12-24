#!/bin/bash
# setup.sh [STEP ...]: what final.sh needs, in a new Ubuntu 24.04 container, as root, from a clone of this repository. Steps, by default all, in this order:
#   packages   Ubuntu's: the libraries that the ten packages of matrix.txt are compiled with, the servers that programs and suites start, Rust if there is none
#   python     FINAL_WORK/cpython-env: an environment of CPython 3.12.13 (uv), where many.py installs the same packages to compare
#   sources    FINAL_WORK/src: the sources of the packages whose suite is run, from PyPI, their SHA-256 verified
# The interpreter itself is made by tests/build.sh. A step that is done is not done again. Network: Ubuntu's archive, PyPI, crates.io, github.com (uv's CPython).
# FINAL_WORK: default .lake/final of the repository.
set -eo pipefail
H=$(dirname "$(readlink -f "$0")"); W=$(realpath -m "${FINAL_WORK:-$H/../../.lake/final}"); mkdir -p "$W/src"
for s in ${*:-packages python sources}; do echo "== $(date -u +%H:%M:%S) $s"; case $s in
  packages)
    export DEBIAN_FRONTEND=noninteractive; apt-get update -q | tail -n 1
    apt-get install -y -q --no-upgrade gcc g++ make pkg-config git curl xz-utils zstd binutils libffi-dev libssl-dev \
      libpq-dev libxml2-dev libxslt1-dev libjpeg-dev libtiff-dev zlib1g-dev libldap2-dev libsasl2-dev libev-dev postgresql slapd ldap-utils libtk8.6 | tail -n 1
    command -v cargo > /dev/null || { curl -sSf https://static.rust-lang.org/rustup/dist/x86_64-unknown-linux-gnu/rustup-init -o "$W/rustup-init"; chmod +x "$W/rustup-init"; "$W/rustup-init" -y -q --profile minimal; }
    PATH=$PATH:$HOME/.cargo/bin cargo --version ;;
  python)
    command -v uv > /dev/null || python3 -m pip install -q --break-system-packages uv
    [ -x "$W/cpython-env/bin/python" ] || { uv python install -q 3.12.13; "$(uv python find --no-project 3.12.13)" -m venv "$W/cpython-env"; }
    "$W/cpython-env/bin/python" -m pip --version ;;
  sources)
    for x in $(cut -d'|' -f2 "$H/suites.txt" | grep ==); do n=${x%==*} v=${x#*==}; [ -d "$W/src/$n" ] && continue
      # the source archive that PyPI names, with its hash
      read -r url sum < <(curl -sSf --retry 4 "https://pypi.org/pypi/$n/$v/json" | python3 -I -c 'import json, sys; print(*next((u["url"], u["digests"]["sha256"]) for u in json.load(sys.stdin)["urls"] if u["packagetype"] == "sdist"))')
      curl -sSf --retry 4 "$url" -o "$W/src/$n.tar.gz"; echo "$sum  $W/src/$n.tar.gz" | sha256sum -c --quiet
      rm -rf "$W/src/$n.n"; mkdir "$W/src/$n.n"; tar -xzf "$W/src/$n.tar.gz" --no-same-owner -C "$W/src/$n.n"
      # started from here, the tests would import the sources, that have no compiled module, and not the installed package
      [ $n != multidict ] || mv "$W/src/$n.n/$n-$v/multidict" "$W/src/$n.n/$n-$v/multidict.src"
      mv "$W/src/$n.n/"*/ "$W/src/$n"; rmdir "$W/src/$n.n"; rm "$W/src/$n.tar.gz"; echo "$n $v"; done ;;
  *) echo "unknown step $s"; exit 1 ;;
esac; done
