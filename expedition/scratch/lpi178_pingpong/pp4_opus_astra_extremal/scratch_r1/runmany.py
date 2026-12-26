import sys, json, os, time
from concurrent.futures import ProcessPoolExecutor
from law import law_profile
from cpsat import solve
def job(args):
    k,n,to=args
    prof,c=law_profile(k,n)
    if min(prof)<0: return (k,n,c,prof,"NEG",None,0)
    t0=time.time()
    st,cols=solve(k,n,prof,timeout=to,workers=4)
    return (k,n,c,prof,st,cols,time.time()-t0)
if __name__=="__main__":
    k=int(sys.argv[1]); ns=eval(sys.argv[2]); to=float(sys.argv[3]); out=sys.argv[4]
    res={}
    if os.path.exists(out): res=json.load(open(out))
    todo=[(k,n,to) for n in ns if str(n) not in res or res[str(n)]["status"] not in("OPTIMAL","FEASIBLE")]
    with ProcessPoolExecutor(4) as ex:
        for k_,n,c,prof,st,cols,dt in ex.map(job,todo):
            print(f"k={k_} n={n} c={c} {dict(sorted(prof.items()))} {st} {dt:.0f}s",flush=True)
            res[str(n)]={"c":c,"profile":{str(a):b for a,b in prof.items()},"status":st,
                         "cols":[''.join(map(str,x)) for x in cols] if cols else None}
            json.dump(res,open(out,"w"),indent=0)
