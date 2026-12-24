import sys, time, json
sys.path.insert(0,".")
import mu_lib as M
res=[]
t0all=time.time()
for m in range(2,31):
    n=m**3+1; t=m*m
    t0=time.time()
    w=M.has_mu_ge_r2(n,t)
    res.append({"m":m,"n":n,"t":t,"has_ge": w is not None,"witness":w})
    print(f"R=2 m={m} n={n} t=m^2={t} drop_holds={w is None} witness={w} time={round(time.time()-t0,2)}", flush=True)
print("TOTAL_TIME", round(time.time()-t0all,1))
print("JSON=",json.dumps(res))
