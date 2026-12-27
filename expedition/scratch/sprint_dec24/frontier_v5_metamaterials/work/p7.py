import sys,time; sys.path.insert(0,'../deliverable'); import run_all as r
n,rho,R,k,j,m,s=sys.argv[1],*map(float,sys.argv[2:8]); t=time.time(); o=r.task_K(n,rho,R,int(k),j,m,int(s)); print(f"{time.time()-t:6.1f}s {n} rho {rho} R {R} tip {k} seed {s}", {a:(round(b/rho,3) if a[0]=='K' else b) for a,b in o.items()},flush=True)
