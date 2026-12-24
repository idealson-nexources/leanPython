#!/bin/bash
# WT=worktree user.sh our BIN MODS | user.sh cpy | user.sh diff : 61 files of the suite as an ordinary user (uid 65534) and with 28 locales.
# The rest of the measure runs as root and without locales: files without rights and the real locales are only seen here.
# Everything stands in FINAL_USER (default /tmp/nr), that this user can read and that `../setup.sh user` makes: c (CPython 3.12.16 and its suite), loc (the
# locales of `locales`), ours (binary, library, test modules), out (what each file said: cpy-* comes from ../reference, `user.sh cpy` makes it again).
N=${FINAL_USER:-/tmp/nr}; here=$(dirname "$(readlink -f "$0")"); tag=$1; J=${JOBS:-2}
one() {
  tag=$1; n=$2
  w=$(mktemp -d -p $N/work); chown nobody:nogroup $w; cd $w
  if [ $tag = our ]; then
    e=(LEANPYTHON_LIB=$N/ours/PythonLib/src:$N/ours/PythonLib/cpython:$N/ours/mods:$N/ours/suite LD_PRELOAD=$N/ours/mods/missing.so); x=$N/ours/lp
    # as final.py: with the library inside the binary
    case $n in test_import*|test_compileall|test_py_compile) e[0]=PYTHONPATH=$N/ours/mods:$N/ours/suite ;; esac
  else e=(PYTHONNOUSERSITE=1); x=$N/c/python; fi
  timeout 900 setpriv --reuid=65534 --regid=65534 --clear-groups env -i PATH=$PATH HOME=$N/home TMPDIR=/tmp LANG=C.UTF-8 LOCPATH=$N/loc LIMIT=100 "${e[@]}" \
    $x $N/run.py $n > $N/out/$tag-$n.txt 2>&1 < /dev/null
  echo "$tag $n $(grep -a ^RESULT $N/out/$tag-$n.txt || tail -c 200 $N/out/$tag-$n.txt)"
}
export -f one; export N
case $tag in
  our)
    : ${WT:?the worktree of the library}; cp "$2" $N/ours/lp.n && mv $N/ours/lp.n $N/ours/lp
    cp -r --remove-destination $WT/PythonLib $N/ours/ && cp -r --remove-destination $3/. $N/ours/mods/ && cp $WT/tests/cpython/run.py $N/run.py && chmod -R a+rX $N/ours || exit 1
    # for programs started with -I
    mkdir -p $N/lib/python3.12/site-packages; rm -f $N/lib/python3.12/site-packages/testmods.pth
    # links, not a .pth file: test_site skips a test if it finds one
    ln -sf $N/ours/mods/*.so $N/lib/python3.12/site-packages/; chmod -R a+rX $N/lib
    xargs -P$J -n1 bash -c 'one our $1' _ < ${NAMES:-$here/names} | tee $N/our.log ;;
  cpy) cp $here/../../cpython/run.py $N/run.py; xargs -P$J -n1 bash -c 'one cpy $1' _ < ${NAMES:-$here/names} | tee $N/cpy.log ;;
  diff) python3 - $N/out ${NAMES:-$here/names} $here/../../cpython/known.txt <<'P'
import re, sys
out, names, known = sys.argv[1:]
rules = [[x.strip() for x in l.split(" | ", 2)] for l in open(known) if l.strip() and l[0] != "#"]
def read(tag, n):
    t = open(f"{out}/{tag}-{n}.txt", errors="replace").read()
    r = re.search(r"^RESULT \S+ run (\d+)", t, re.M)
    return r and int(r[1]), {w for w in re.findall(r"^(?:FAIL|ERROR): \S+ \(([^)\n]*)\)", t, re.M)}, dict(re.findall(r"^SKIP (.*?) \| (.*)$", t, re.M))
same = total = fails = skips = 0
for n in open(names).read().split():
    a, b = read("our", n), read("cpy", n)
    total += b[0] or 0
    said = []
    if a[0] != b[0]: said.append(f"runs {a[0]}, CPython {b[0]}")
    for t in sorted(a[1] - b[1]):
        k = next((f"{k}: {w}" for p, k, w in rules if re.search(p, t)), "?"); fails += 1; said.append(f"fails {t} [{k}]")
    for t in sorted(set(a[2]) - set(b[2])): skips += 1; said.append(f"skips {t}: {a[2][t]}")
    if said: print(n, *said, sep="\n   ")
    else: same += 1
print(f"{same} files of {len(open(names).read().split())} as CPython, which runs {total} tests in them; {fails} fail here only, {skips} are skipped here only")
P
  ;;
  *) sed -n 2,4p "$0"; exit 1 ;;
esac
