# stacks.py: each bad case of limit.txt under gdb, until it falls (at most 4 times); which function, called by whom
import re,subprocess,concurrent.futures as cf,os
L="/home/user/leanPython/.lake/"; PY=L+"gel3/limit/env/bin/python"
bad=[l.split("|")[0].split()[1:] for l in open(L+"results/69fc463/limit.txt") if l.startswith("BAD")]
def short(x):
    m=re.match(r"#\d+ +(?:0x\w+ in )?(\S.*?) \(.*?(?: from (\S+))?$",x); n=m[1] if m else x
    n=re.sub(r"^lp_LeanPython_(LeanPython_VM_)?","",n); return n+(" ["+os.path.basename(m[2]).split(".")[0]+"]" if m and m[2] else "")
def one(c):
    for t in range(4):
        r=subprocess.run(["gdb","-q","-batch","-ex","set confirm off","-ex","handle all nostop noprint pass","-ex","handle SIGSEGV SIGABRT stop print","-ex","run","-ex","bt 40","--args",PY,"-W","ignore",L+"oj/lim/case.py",*c,"6"],capture_output=True,text=True,errors="replace",env=os.environ|{"LEAN_ABORT_ON_PANIC":"1"})
        f=[short(l) for l in r.stdout.split("\n") if l.startswith("#")]
        if f:
            sig=re.search(r"received signal (\w+)",r.stdout)[1]
            f=[x for x in f if not re.search(r"pthread_kill|GI_raise|GI_abort|abort_on_panic|lean_internal_panic",x)]
            return c,t+1,sig,f[:9]
    return c,4,"no crash",[(r.stdout+r.stderr).strip()[-300:]]
g={}
with cf.ThreadPoolExecutor(2) as p:
    for c,t,s,f in p.map(one,bad): g.setdefault((s,f[0]),[]).append((c,t,f))
for (s,f),v in sorted(g.items(),key=lambda x:-len(x[1])):
    print(f"== {len(v)} cases: {s} in {f}")
    for c,t,b in v: print("  "," ".join(c),f"(try {t}):"," < ".join(b))
