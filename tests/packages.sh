#!/bin/bash
# pip, setuptools, wheel, build and real packages with leanPython. Needs PyPI, and a C compiler for the native packages.
#   tests/packages.sh [name ...]      e.g. tests/packages.sh tools editable markupsafe lxml
# Names: the functions `t_*` below and the lines of tests/packages/matrix.txt; without names, all of them.
# One line per name, logs in $OUT (default .lake/packages).
#   EXE   interpreter (default .lake/build/bin/leanPython);  T  seconds for each name (default 1800)
#   SUITE=1  run the packages' own tests too
#   MODE  for the matrix: source (compile, default) or wheel (binaries of PyPI)
cd "$(dirname "$0")/.." || exit 1
ROOT=$PWD
EXE=$(realpath "${EXE:-.lake/build/bin/leanPython}")
OUT=${OUT:-$ROOT/.lake/packages}
MODE=${MODE:-source}
mkdir -p "$OUT"; OUT=$(realpath "$OUT")
export EXE OUT MODE ROOT SUITE PIP_DISABLE_PIP_VERSION_CHECK=1 PIP_NO_INPUT=1

die() { echo "FAILED: $*"; exit 1; }
# fresh NAME [PACKAGE ...]: a new virtual environment that is made active
fresh() {
  local dir=$OUT/$1; shift
  rm -rf "$dir"
  "$EXE" -m venv "$dir" || die venv
  export VIRTUAL_ENV=$dir PATH=$dir/bin:$PATH
  cd "$dir" || die cd
  [ $# = 0 ] || pip install -q "$@" || die "pip install $*"
}
same() { [ "$1" = "$2" ] || die "got '$1', expected '$2'"; }
# project DIR NAME BACKEND REQUIREMENT: a package with a module, data and a console script
project() {
  mkdir -p "$1/src/$2/data"
  cat > "$1/pyproject.toml" <<END
[build-system]
requires = ["$4"]
build-backend = "$3"
[project]
name = "$2"
version = "1.2.3"
description = "A package"
requires-python = ">=3.8"
dependencies = ["packaging"]
[project.scripts]
$2-run = "$2.cli:main"
END
  printf '"""A package"""\n__version__ = "1.2.3"\nvalue = 1\n' > "$1/src/$2/__init__.py"
  printf 'import sys\nfrom importlib.resources import files\nimport %s\n\ndef main():\n    print(%s.value, files("%s").joinpath("data/x.txt").read_text().strip(), sys.argv[1:])\n    return 3\n' "$2" "$2" "$2" > "$1/src/$2/cli.py"
  echo hello > "$1/src/$2/data/x.txt"
  echo "# $2" > "$1/README.md"
}

t_tools() {
  fresh tools
  pip --version && pip install -U pip setuptools wheel build || die install
  pip --version && pip check || die check
  python -c 'import setuptools, wheel, build' || die import
  pip list && pip show -f wheel | grep -q METADATA || die show
  pip freeze --all | grep -q '^setuptools==' || die freeze
}
# real packages go before the replacements that the interpreter holds
t_replaced() {
  fresh replaced typing_extensions pyyaml pytest
  python -c 'import sys, typing_extensions as t, yaml as y; assert all(m.__file__.startswith(sys.prefix) for m in (t, y))' || die order
  echo 'def test(tmp_path): assert tmp_path.is_dir()' > test_x.py
  pytest -q test_x.py | grep '1 passed' && python -c 'import pytest, sys; assert pytest.__file__.startswith(sys.prefix)' || die pytest
}
t_upgrade() {
  fresh upgrade
  pip install -q 'pip==24.0' && pip --version | grep -q 'pip 24.0 ' || die downgrade
  python -m pip install -q -U pip && ! pip --version | grep -q 'pip 24.0 ' || die upgrade
  pip install -q 'six==1.15.0' && pip install -q -U six || die six
  python -c 'import six; assert six.__version__ != "1.15.0"' || die version
}
t_setuptools() {
  fresh setuptools build
  project p demo_st setuptools.build_meta 'setuptools>=61'
  printf '[tool.setuptools.package-data]\ndemo_st = ["data/*.txt"]\n' >> p/pyproject.toml
  python -m build p || die build
  ls p/dist; python -m zipfile -l p/dist/demo_st-1.2.3-py3-none-any.whl | grep data/x.txt || die content
  pip install p/dist/demo_st-1.2.3.tar.gz || die sdist
  same "$(demo_st-run a b)" "1 hello ['a', 'b']"
  pip uninstall -y demo_st || die uninstall
  [ ! -e bin/demo_st-run ] || die "script left"
  python -c 'import demo_st' 2>/dev/null && die "module left"
  pip install --no-deps p/dist/*.whl && pip check || die wheel
}
t_setup_py() {
  fresh setup_py setuptools wheel
  mkdir q; echo 'x = 1' > q/oldmod.py
  printf 'from setuptools import setup\nsetup(name="oldmod", version="0.1", py_modules=["oldmod"], entry_points={"console_scripts": ["oldmod=oldmod:f"]})\n' > q/setup.py
  (cd q && python setup.py sdist bdist_wheel) || die setup.py
  pip install --no-build-isolation ./q || die install
  python -c 'import oldmod; assert oldmod.x == 1' || die import
}
t_editable() {
  fresh editable
  local b
  for b in setuptools.build_meta:setuptools hatchling.build:hatchling flit_core.buildapi:flit_core poetry.core.masonry.api:poetry-core; do
    local n=demo_${b#*:}; n=${n//-/_}
    project "$n" "$n" "${b%:*}" "${b#*:}"
    pip install -e "./$n" || die "$b"
    same "$("$n-run" x)" "1 hello ['x']"
    sed -i 's/^value = 1/value = 2/' "$n/src/$n/__init__.py"
    same "$("$n-run" x)" "2 hello ['x']"
    pip uninstall -q -y "$n" || die "uninstall $b"
  done
}
t_backends() {
  fresh backends build
  local b
  for b in hatchling.build:hatchling flit_core.buildapi:flit_core poetry.core.masonry.api:poetry-core pdm.backend:pdm-backend; do
    local n=demo_${b#*:}; n=${n//-/_}
    project "$n" "$n" "${b%:*}" "${b#*:}"
    python -m build "$n" || die "$b"
    pip install "$n"/dist/*.whl || die "install $b"
    same "$("$n-run" x)" "1 hello ['x']"
  done
}
t_requirements() {
  fresh requirements
  printf 'idna==3.7\nsix>=1.16 ; python_version >= "3"\ncolorama ; sys_platform == "win32"\n-c constraints.txt\nrequests[socks]\n' > requirements.txt
  echo 'urllib3<2.3' > constraints.txt
  pip install -r requirements.txt || die install
  python -c 'import idna, requests, socks, urllib3; assert idna.__version__ == "3.7"; assert urllib3.__version__ < "2.3"' || die versions
  pip list | grep -i colorama && die marker
  pip freeze > frozen.txt; pip uninstall -q -y -r frozen.txt && same "$(pip freeze)" "" || die uninstall
  pip download -q -d down 'six==1.16.0' && pip install -q --no-index --find-links down six || die download
  pip hash down/*.whl | grep -q sha256: || die hash
  printf 'idna==3.7 --hash=sha256:%064d\n' 0 > bad.txt
  pip install -r bad.txt 2>&1 | grep -q 'DO NOT MATCH' || die "hash not checked"
}
t_wheel() {
  fresh wheel wheel
  pip wheel -w wheels --no-binary six,docopt six docopt || die wheel
  ls wheels; pip install -q --no-index --find-links wheels six docopt || die install
  wheel unpack wheels/docopt*.whl -d un && mkdir re && wheel pack un/docopt* -d re && wheel tags --python-tag py3 re/docopt*.whl || die tool
}
t_dev() {
  fresh dev setuptools
  python - <<'END' || die variables
import os, sysconfig
include = sysconfig.get_config_var("INCLUDEPY")
assert include == sysconfig.get_path("include"), include
for name in "Python.h", "pyconfig.h", "internal/pycore_frame.h", "cpython/object.h":
    assert os.path.isfile(f"{include}/{name}"), name
END
  echo '#include <Python.h>' > a.c
  gcc $(python -m _dev config --cflags) -Werror -c a.c || die header
  g++ -x c++ $(python -m _dev config --includes) -c a.c -o b.o || die 'C++ header'
  printf '#define Py_BUILD_CORE\n#include <Python.h>\n#include <internal/pycore_frame.h>\n' > c.c
  gcc $(python -m _dev config --includes) -c c.c || die 'internal header'
}
t_install() {
  rm -rf "$OUT/prefix"
  "$EXE" -m _dev install "$OUT/prefix" || die install
  same "$("$OUT/prefix/bin/python3.12-config" --prefix)" "$OUT/prefix"
  same "$(PKG_CONFIG_PATH=$OUT/prefix/lib/pkgconfig pkg-config --cflags python3 | xargs)" "-I$OUT/prefix/include/python3.12"
  EXE=$OUT/prefix/bin/python3 t_dev
  same "$(cd "$OUT/dev" && bin/python -c 'import sysconfig; print(sysconfig.get_path("include"))')" "$OUT/prefix/include/python3.12"
}
# a line of the matrix: name | requirements | options of pip | command for its own tests
package() {
  local line name req opts suite
  line=$(grep "^$1 *|" tests/packages/matrix.txt) || die "unknown name $1"
  IFS='|' read -r name req opts suite <<< "$line"
  fresh "$1"
  if [ "$MODE" = wheel ]; then binaries $req; else pip install --no-binary="$1" $opts $req || die install; fi
  # -P: the program has the name of the package
  # its output was recorded from CPython 3.12
  python -W ignore -P "$ROOT/tests/packages/$1.py" > use.txt || die "use (status $?)"
  diff "$ROOT/tests/packages/$1.out" use.txt || die "values differ from those of CPython"
  if [ -n "$SUITE" ] && [ -n "${suite// }" ]; then
    pip install -q pytest && pip download -q --no-deps --no-binary=:all: -d sources "$1" || die sources
    tar xf sources/*.tar.gz -C sources && cd sources/*/ && bash -c "$suite" || die suite
  fi
}
# Binary wheels of PyPI for CPython 3.12, unpacked by hand as long as their tags are not ours.
binaries() {
  local tags=() v
  for v in 2_34 2_28 2_17; do tags+=(--platform "manylinux_${v}_x86_64"); done
  pip download -d wheels --only-binary=:all: --python-version 312 --implementation cp --abi cp312 --abi abi3 --abi none "${tags[@]}" \
    --platform manylinux2014_x86_64 --platform any "${@/#psycopg2/psycopg2-binary}" || die download
  python - <<'END' || die unpack
import glob, os, sysconfig, zipfile
site = sysconfig.get_path("platlib")
for wheel in glob.glob("wheels/*.whl"):
    zipfile.ZipFile(wheel).extractall(site)
ours, theirs = sysconfig.get_config_var("EXT_SUFFIX"), ".cpython-312-x86_64-linux-gnu.so"
for name in glob.glob(f"{site}/**/*{theirs}", recursive=True):
    os.rename(name, name.removesuffix(theirs) + ours)
END
}
export -f die fresh same project package binaries $(declare -F | sed -n 's/.* \(t_\)/\1/p')

[ $# = 0 ] && set -- $(declare -F | sed -n 's/.* t_//p') $(sed -n 's/^\([a-z][^ |]*\).*/\1/p' tests/packages/matrix.txt)
bad=0
for n; do
  if declare -F "t_$n" > /dev/null; then run="t_$n"; else run="package $n"; fi
  s=$SECONDS
  if timeout "${T:-1800}" bash -c "$run" > "$OUT/$n.log" 2>&1 < /dev/null; then echo "ok     $n $((SECONDS - s)) s"
  else echo "FAILED $n $((SECONDS - s)) s: $(grep -v '^ *$' "$OUT/$n.log" | tail -n 1 | cut -c1-200)"; bad=1; fi
done
exit $bad
