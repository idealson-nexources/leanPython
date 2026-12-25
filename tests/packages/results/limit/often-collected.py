# gcs.py ENVPYTHON OUT: each operation of leaks.txt for some seconds, with gc.collect() and automatic collections often; which are ended by a signal?
import concurrent.futures as cf, glob, os, subprocess, sys
py, L = sys.argv[1], "/home/user/leanPython/.lake/"; W=sys.argv[2]; os.makedirs(W,exist_ok=True)
def one(f):
    n=os.path.basename(f)[:-3]; s=open(f).read(); g=W+"/"+n+".py"; open(g,"w").write("import gc; gc.set_threshold(150)\n"+s)
    c=[py,"-P","-W","ignore",g,"0.7","3"]
    if n.startswith("psycopg2") or n.startswith("asyncpg"): c=[L+"../tests/packages/suites/psycopg2.sh"]+c
    try: r=subprocess.run(c,capture_output=True,text=True,errors="replace",timeout=150,cwd=W,env=os.environ|{"KEEP":"1","LEAK_CERT":L+"keep/cert.pem","LEAN_ABORT_ON_PANIC":"1"})
    except subprocess.TimeoutExpired: return n,"time",""
    return n,r.returncode,(r.stderr.strip().split("\n") or [""])[-1][:160]
fs=sorted(glob.glob(L+"fix/leaks/src/*.py")); bad=0
with cf.ThreadPoolExecutor(2) as p:
    for n,c,e in p.map(one,fs):
        if c!=0: bad+=1; print(n,c,e,flush=True)
print(len(fs)-bad,"of",len(fs),"end well",flush=True)
